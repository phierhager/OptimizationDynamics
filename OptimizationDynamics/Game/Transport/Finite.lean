/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Order.Monotone.Monovary
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Optimal transport between finite distributions

A *coupling* of weight vectors `p : α → ℝ` and `q : β → ℝ` on finite sets is a nonnegative
matrix `π` with row sums `p` and column sums `q`; its *transport cost* for a ground cost `c` is
`∑ a, ∑ b, π a b * c a b`, and the *optimal transport cost* is the infimum over couplings.

Two facts are proved. First, any coupling of `p` and `q` bounds the difference of expectations of
an `L`-Lipschitz function by `L` times its transport cost (the easy half of
Kantorovich–Rubinstein duality), which controls the sensitivity of expected payoffs to beliefs.
Second, between two uniform distributions on `N` points `x i` and `y i` that are sorted in the same
order (`Monovary x y`), the quadratic optimal transport cost is attained by the *sorted
matching*: `min_P N⁻¹ ∑ᵢ ∑ⱼ Pᵢⱼ (x i - y j)² = N⁻¹ ∑ᵢ (x i - y i)²` over doubly stochastic `P`
(Birkhoff's theorem plus the rearrangement inequality).

## Main definitions

* `Transport.IsCoupling p q π`, `Transport.transportCost c π`, `Transport.optimalTransportCost`.

## Main results

* `Transport.lipschitzExpectationBound_of_coupling`: the Lipschitz expectation bound;
  `Transport.abs_sum_mul_sub_sum_mul_le_mul_sum_abs`: the total-variation bound.
* `Transport.isLeast_quadraticCost`: the sorted matching is optimal among doubly stochastic
  couplings.
* `Transport.optimalTransportCost_uniform_eq`: the same in the language of couplings.
-/

@[expose] public section

open Finset Matrix

namespace OptimizationDynamics.Transport

variable {α β : Type*} [Fintype α] [Fintype β]

/-- `π` is a *coupling* of the weight vectors `p` and `q`: `π ≥ 0` with row sums `p` and column
sums `q`. -/
def IsCoupling (p : α → ℝ) (q : β → ℝ) (π : α → β → ℝ) : Prop :=
  (∀ a b, 0 ≤ π a b) ∧ (∀ a, ∑ b, π a b = p a) ∧ ∀ b, ∑ a, π a b = q b

/-- The *transport cost* `∑ a, ∑ b, π a b * c a b` of the plan `π` for the ground cost `c`. -/
def transportCost (c : α → β → ℝ) (π : α → β → ℝ) : ℝ :=
  ∑ a, ∑ b, π a b * c a b

/-- The *optimal transport cost* between `p` and `q` for the ground cost `c`: the infimum of the
transport costs of all couplings. If `p` and `q` admit no coupling (e.g. different total masses or
negative weights), this is `sInf ∅ = 0`, a junk value; statements about it assume that couplings
exist (see `optimalTransportCost_uniform_eq`). -/
noncomputable def optimalTransportCost (p : α → ℝ) (q : β → ℝ) (c : α → β → ℝ) : ℝ :=
  sInf (transportCost c '' {π | IsCoupling p q π})

/-- **Lipschitz expectation bound.** If `π` couples `p` and `q` on `α` and `|f a - f b| ≤ L c a b`
for all `a, b`, then `|∑ a, p a * f a - ∑ a, q a * f a| ≤ L * transportCost c π`. -/
@[main_result, folklore]
theorem lipschitzExpectationBound_of_coupling {p q : α → ℝ} {π : α → α → ℝ} (hπ : IsCoupling p q π)
    {c : α → α → ℝ} {f : α → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * c a b) :
    |∑ a, p a * f a - ∑ a, q a * f a| ≤ L * transportCost c π := by
  have hleft : ∑ a, p a * f a = ∑ a, ∑ b, π a b * f a := by
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← hπ.2.1 a, sum_mul]
  have hright : ∑ a, q a * f a = ∑ a, ∑ b, π a b * f b := by
    rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← hπ.2.2 b, sum_mul]
  rw [hleft, hright, ← sum_sub_distrib, transportCost, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hπ.1 a b)]
  calc π a b * |f a - f b| ≤ π a b * (L * c a b) := mul_le_mul_of_nonneg_left (hf a b) (hπ.1 a b)
    _ = L * (π a b * c a b) := by ring

/-- If some coupling has transport cost at most `ε`, the expectations of an `L`-Lipschitz
function, `L ≥ 0`, differ by at most `L ε`. -/
theorem abs_sum_mul_sub_sum_mul_le_of_exists {p q : α → ℝ} {c : α → α → ℝ} {ε : ℝ}
    (h : ∃ π, IsCoupling p q π ∧ transportCost c π ≤ ε) {f : α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * c a b) : |∑ a, p a * f a - ∑ a, q a * f a| ≤ L * ε := by
  obtain ⟨π, hπ, hcost⟩ := h
  exact (lipschitzExpectationBound_of_coupling hπ hf).trans (mul_le_mul_of_nonneg_left hcost hL)

/-- **Total-variation bound.** Changing the weights from `p` to `q` changes the expectation of a
function bounded by `B` by at most `B ∑ a, |p a - q a|`. -/
theorem abs_sum_mul_sub_sum_mul_le_mul_sum_abs {p q g : α → ℝ} {B : ℝ}
    (hg : ∀ a, |g a| ≤ B) : |∑ a, p a * g a - ∑ a, q a * g a| ≤ B * ∑ a, |p a - q a| := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg a) (abs_nonneg _)

/-! ### The sorted matching is optimal -/

section Sorted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ι → ℝ}

/-- The correlation `∑ᵢ ∑ⱼ Pᵢⱼ x i y j` of a doubly stochastic `P` is at most the correlation
`∑ᵢ x i y i` of the identity matching, if `x` and `y` monovary (Birkhoff + rearrangement). -/
theorem sum_sum_mul_le_of_mem_doublyStochastic (hxy : Monovary x y) {P : Matrix ι ι ℝ}
    (hP : P ∈ doublyStochastic ℝ ι) : ∑ i, ∑ j, P i j * (x i * y j) ≤ ∑ i, x i * y i := by
  obtain ⟨w, hw0, hw1, hwP⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  have hentry : ∀ i j, P i j = ∑ σ : Equiv.Perm ι, w σ * σ.permMatrix ℝ i j := by
    intro i j
    rw [← hwP]
    simp [Matrix.sum_apply]
  have hperm : ∀ σ : Equiv.Perm ι, ∑ i, ∑ j, σ.permMatrix ℝ i j * (x i * y j) =
      ∑ i, x i * y (σ i) := fun σ ↦
    sum_congr rfl fun i _ ↦ by simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  calc ∑ i, ∑ j, P i j * (x i * y j)
      = ∑ σ : Equiv.Perm ι, w σ * ∑ i, ∑ j, σ.permMatrix ℝ i j * (x i * y j) := by
        have key : ∀ i j, P i j * (x i * y j) =
            ∑ σ : Equiv.Perm ι, w σ * (σ.permMatrix ℝ i j * (x i * y j)) := fun i j ↦ by
          rw [hentry, sum_mul]
          exact sum_congr rfl fun σ _ ↦ by ring
        rw [sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ key i j,
          sum_congr rfl fun i _ ↦ sum_comm, sum_comm]
        simp only [mul_sum]
    _ = ∑ σ : Equiv.Perm ι, w σ * ∑ i, x i * y (σ i) := by simp only [hperm]
    _ ≤ ∑ σ : Equiv.Perm ι, w σ * ∑ i, x i * y i :=
        sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left hxy.sum_mul_comp_perm_le_sum_mul (hw0 σ)
    _ = ∑ i, x i * y i := by rw [← sum_mul, hw1, one_mul]

/-- For a doubly stochastic `P`, the quadratic cost splits into the two second moments and the
correlation: `∑ᵢ ∑ⱼ Pᵢⱼ (x i - y j)² = ∑ᵢ x i² - 2 ∑ᵢ ∑ⱼ Pᵢⱼ x i y j + ∑ⱼ y j²`. -/
theorem sum_sum_mul_sub_sq (P : Matrix ι ι ℝ) (hP : P ∈ doublyStochastic ℝ ι) :
    ∑ i, ∑ j, P i j * (x i - y j) ^ 2 =
      ∑ i, x i ^ 2 - 2 * ∑ i, ∑ j, P i j * (x i * y j) + ∑ j, y j ^ 2 := by
  have e1 : ∑ i, ∑ j, P i j * x i ^ 2 = ∑ i, x i ^ 2 :=
    sum_congr rfl fun i _ ↦ by rw [← sum_mul, sum_row_of_mem_doublyStochastic hP i, one_mul]
  have e2 : ∑ i, ∑ j, P i j * y j ^ 2 = ∑ j, y j ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ by rw [← sum_mul, sum_col_of_mem_doublyStochastic hP j, one_mul]
  rw [← e1, ← e2, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- **The sorted matching is optimal** (finite, equal-weight quadratic Kantorovich problem). If
`x` and `y` monovary, the minimum of `N⁻¹ ∑ᵢ ∑ⱼ Pᵢⱼ (x i - y j)²` over doubly stochastic `P` is
attained at the identity and equals `N⁻¹ ∑ᵢ (x i - y i)²`, where `N` is the number of points. -/
@[main_result, folklore]
theorem isLeast_quadraticCost (hxy : Monovary x y) :
    IsLeast {r | ∃ P ∈ doublyStochastic ℝ ι,
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, P i j * (x i - y j) ^ 2 = r}
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - y i) ^ 2) := by
  refine ⟨⟨1, one_mem _, ?_⟩, ?_⟩
  · congr 1
    exact sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply]
  · rintro r ⟨P, hP, rfl⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdiag : ∑ i, (x i - y i) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y i + ∑ j, y j ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hdiag, sum_sum_mul_sub_sq P hP]
    linarith [sum_sum_mul_le_of_mem_doublyStochastic hxy hP]

/-- Couplings of two uniform distributions on `N > 0` points are the doubly stochastic matrices
divided by `N`. -/
theorem isCoupling_uniform_iff [Nonempty ι] {π : ι → ι → ℝ} :
    IsCoupling (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) π ↔
      ((Fintype.card ι : ℝ) • Matrix.of π) ∈ doublyStochastic ℝ ι := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [mem_doublyStochastic_iff_sum, IsCoupling]
  simp only [Matrix.smul_apply, of_apply, smul_eq_mul, ← mul_sum]
  refine and_congr ⟨fun h i j ↦ mul_nonneg hNpos.le (h i j),
    fun h i j ↦ nonneg_of_mul_nonneg_right (h i j) hNpos⟩ (and_congr ?_ ?_) <;>
  exact forall_congr' fun i ↦ ⟨fun h ↦ by rw [h, mul_inv_cancel₀ hN],
    fun h ↦ by field_simp; linarith⟩

omit [DecidableEq ι] in
/-- **The optimal quadratic transport cost between uniform empirical distributions of
monovarying point sets** is the cost of the sorted matching. -/
theorem optimalTransportCost_uniform_eq [Nonempty ι] (hxy : Monovary x y) :
    optimalTransportCost (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
      (fun i j ↦ (x i - y j) ^ 2) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - y i) ^ 2 := by
  classical
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨⟨P, hP, hcost⟩, -⟩ := isLeast_quadraticCost hxy
    refine ⟨fun i j ↦ (Fintype.card ι : ℝ)⁻¹ * P i j, isCoupling_uniform_iff.mpr ?_, ?_⟩
    · convert hP using 1
      ext i j
      simp [hN]
    · rw [← hcost, transportCost, mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  · rintro r ⟨π, hπ, rfl⟩
    have hP := isCoupling_uniform_iff.mp hπ
    refine ((isLeast_quadraticCost hxy).2 ⟨_, hP, rfl⟩).trans_eq ?_
    rw [transportCost, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, of_apply, smul_eq_mul]
    field_simp

end Sorted

end OptimizationDynamics.Transport

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Transport.abs_sum_mul_sub_sum_mul_le :=
  OptimizationDynamics.Transport.lipschitzExpectationBound_of_coupling

end OptimizationDynamics
