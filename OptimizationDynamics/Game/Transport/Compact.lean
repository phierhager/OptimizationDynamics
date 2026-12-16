/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.Finite
import OptimizationDynamics.Meta.Provenance

/-!
# Compact finite coupling polytopes and attained transport costs

The existing real coupling matrices form a compact convex polytope, even for
infeasible marginals. Feasibility is exactly nonnegativity and equality of total
mass. A normalized product constructs a coupling for positive mass; the zero-mass
case is proved separately. Compactness then constructs an actual minimizing plan
for any real cost matrix, including negative costs and rectangular index sets.
No alternate coupling predicate or transport-cost definition is introduced.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace OptimizationDynamics.Transport

variable {α β : Type*} [Fintype α] [Fintype β]
  {p : α → ℝ} {q : β → ℝ} {π : α → β → ℝ}

/-- Every entry of a nonnegative coupling is bounded by its row marginal. -/
theorem IsCoupling.le_left (hπ : IsCoupling p q π) (a : α) (b : β) : π a b ≤ p a := by
  classical
  exact (single_le_sum (fun j _ ↦ hπ.1 a j) (mem_univ b)).trans_eq (hπ.2.1 a)

/-- Every entry of a nonnegative coupling is bounded by its column marginal. -/
theorem IsCoupling.le_right (hπ : IsCoupling p q π) (a : α) (b : β) : π a b ≤ q b := by
  classical
  exact (single_le_sum (fun i _ ↦ hπ.1 i b) (mem_univ a)).trans_eq (hπ.2.2 b)

/-- A coupling has nonnegative row marginals, including when a column index type is empty. -/
theorem IsCoupling.nonneg_left (hπ : IsCoupling p q π) (a : α) : 0 ≤ p a := by
  rw [← hπ.2.1 a]
  exact sum_nonneg fun b _ ↦ hπ.1 a b

/-- A coupling has nonnegative column marginals. -/
theorem IsCoupling.nonneg_right (hπ : IsCoupling p q π) (b : β) : 0 ≤ q b := by
  rw [← hπ.2.2 b]
  exact sum_nonneg fun a _ ↦ hπ.1 a b

/-- Both marginals of a coupling have the same finite total mass. -/
theorem IsCoupling.total_mass (hπ : IsCoupling p q π) : (∑ a, p a) = ∑ b, q b := by
  calc
    (∑ a, p a) = ∑ a, ∑ b, π a b := sum_congr rfl fun a _ ↦ (hπ.2.1 a).symm
    _ = ∑ b, ∑ a, π a b := sum_comm
    _ = ∑ b, q b := sum_congr rfl fun b _ ↦ hπ.2.2 b

/-- A zero row marginal forces every entry in that row to vanish. -/
theorem IsCoupling.eq_zero_of_left (hπ : IsCoupling p q π) {a : α} (ha : p a = 0) (b : β) :
    π a b = 0 := le_antisymm ((hπ.le_left a b).trans_eq ha) (hπ.1 a b)

/-- A zero column marginal forces every entry in that column to vanish. -/
theorem IsCoupling.eq_zero_of_right (hπ : IsCoupling p q π) {b : β} (hb : q b = 0) (a : α) :
    π a b = 0 := le_antisymm ((hπ.le_right a b).trans_eq hb) (hπ.1 a b)

/-- The zero matrix couples the two zero marginals. -/
theorem isCoupling_zero : IsCoupling (0 : α → ℝ) (0 : β → ℝ) (0 : α → β → ℝ) := by
  exact ⟨by simp, by simp, by simp⟩

/-- Finite nonnegative marginals have a coupling exactly when their total masses
agree. The proof constructs a normalized product, with explicit zero-mass handling. -/
@[main_result, folklore]
theorem exists_isCoupling_iff :
    (∃ π, IsCoupling p q π) ↔
      (∀ a, 0 ≤ p a) ∧ (∀ b, 0 ≤ q b) ∧ (∑ a, p a) = ∑ b, q b := by
  classical
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨hπ.nonneg_left, hπ.nonneg_right, hπ.total_mass⟩
  · rintro ⟨hp, hq, hm⟩
    set M := ∑ a, p a
    have hM0 : 0 ≤ M := sum_nonneg fun a _ ↦ hp a
    by_cases hM : M = 0
    · have hpz (a : α) : p a = 0 := le_antisymm
        ((single_le_sum (fun i _ ↦ hp i) (mem_univ a)).trans_eq hM) (hp a)
      have hqz (b : β) : q b = 0 := le_antisymm
        ((single_le_sum (fun j _ ↦ hq j) (mem_univ b)).trans_eq (hm.symm.trans hM)) (hq b)
      refine ⟨0, ?_⟩
      simpa only [show p = 0 from funext hpz, show q = 0 from funext hqz] using
        (isCoupling_zero (α := α) (β := β))
    · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM)
      refine ⟨fun a b ↦ p a * q b / M, fun a b ↦ div_nonneg (mul_nonneg (hp a) (hq b)) hMpos.le,
        fun a ↦ ?_, fun b ↦ ?_⟩
      · rw [← sum_div, ← mul_sum, ← hm]
        exact mul_div_cancel_right₀ _ hM
      · rw [← sum_div, ← sum_mul]
        change M * q b / M = q b
        exact mul_div_cancel_left₀ _ hM

/-- Nonnegativity and prescribed finite row/column sums are closed constraints. -/
theorem isClosed_setOf_isCoupling (p : α → ℝ) (q : β → ℝ) :
    IsClosed {π | IsCoupling p q π} := by
  have hpos : IsClosed {π : α → β → ℝ | ∀ a b, 0 ≤ π a b} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_le continuous_const (by fun_prop)
  have hrow : IsClosed {π : α → β → ℝ | ∀ a, ∑ b, π a b = p a} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_eq (by fun_prop) continuous_const
  have hcol : IsClosed {π : α → β → ℝ | ∀ b, ∑ a, π a b = q b} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_eq (by fun_prop) continuous_const
  exact hpos.inter (hrow.inter hcol)

/-- Couplings form a convex polytope for arbitrary real marginal vectors. -/
theorem convex_setOf_isCoupling (p : α → ℝ) (q : β → ℝ) :
    Convex ℝ {π | IsCoupling p q π} := by
  intro π hπ ρ hρ a b ha hb hab
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hπ.1 i j)) (mul_nonneg hb (hρ.1 i j)), ?_, ?_⟩
  · intro i
    change (∑ j, (a * π i j + b * ρ i j)) = p i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hπ.2.1, hρ.2.1, ← add_mul, hab, one_mul]
  · intro j
    change (∑ i, (a * π i j + b * ρ i j)) = q j
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hπ.2.2, hρ.2.2, ← add_mul, hab, one_mul]

/-- The finite coupling polytope is compact, including when it is empty. -/
@[main_result, folklore]
theorem isCompact_setOf_isCoupling (p : α → ℝ) (q : β → ℝ) :
    IsCompact {π | IsCoupling p q π} := by
  apply (isCompact_Icc (a := (0 : α → β → ℝ)) (b := fun a _ ↦ p a)).of_isClosed_subset
    (isClosed_setOf_isCoupling p q)
  exact fun π hπ ↦ ⟨hπ.1, hπ.le_left⟩

/-- Any finite real cost matrix gives a continuous cost functional. -/
theorem continuous_transportCost (c : α → β → ℝ) : Continuous (transportCost c) := by
  unfold transportCost
  fun_prop

/-- Finite transport cost is linear along affine combinations of plans. -/
theorem transportCost_smul_add (c π ρ : α → β → ℝ) (a b : ℝ) :
    transportCost c (a • π + b • ρ) = a * transportCost c π + b * transportCost c ρ := by
  simp [transportCost, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- Compactness bounds the coupling costs below, even for infeasible marginals. -/
theorem bddBelow_transportCost (p : α → ℝ) (q : β → ℝ) (c : α → β → ℝ) :
    BddBelow (transportCost c '' {π | IsCoupling p q π}) :=
  ((isCompact_setOf_isCoupling p q).image (continuous_transportCost c)).bddBelow

/-- Every actual coupling bounds the existing optimal transport value from above. -/
theorem optimalTransportCost_le (hπ : IsCoupling p q π) (c : α → β → ℝ) :
    optimalTransportCost p q c ≤ transportCost c π :=
  csInf_le (bddBelow_transportCost p q c) (mem_image_of_mem _ hπ)

/-- Every feasible finite transport problem attains its real optimal value.
Costs may have either sign; no minimizing plan is supplied. -/
@[main_result, folklore]
theorem exists_optimalCoupling_of_feasible (hfeas : ∃ π, IsCoupling p q π)
    (c : α → β → ℝ) : ∃ π, IsCoupling p q π ∧ transportCost c π = optimalTransportCost p q c := by
  obtain ⟨π, hπ, hmin⟩ := (isCompact_setOf_isCoupling p q).exists_isMinOn hfeas
    (continuous_transportCost c).continuousOn
  refine ⟨π, hπ, ?_⟩
  exact (IsLeast.csInf_eq ⟨mem_image_of_mem _ hπ,
    by rintro _ ⟨ρ, hρ, rfl⟩; exact hmin hρ⟩).symm

/-- Nonnegative finite marginals of equal mass have an actual optimal coupling
for every finite real cost matrix, including zero total mass. -/
@[main_result, folklore]
theorem exists_optimalCoupling (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hm : (∑ a, p a) = ∑ b, q b) (c : α → β → ℝ) :
    ∃ π, IsCoupling p q π ∧ transportCost c π = optimalTransportCost p q c :=
  exists_optimalCoupling_of_feasible (exists_isCoupling_iff.mpr ⟨hp, hq, hm⟩) c

/-- The cost of additive row/column potentials depends only on the marginals. -/
theorem IsCoupling.transportCost_add_potentials {π : α → β → ℝ} (hπ : IsCoupling p q π)
    (u : α → ℝ) (v : β → ℝ) :
    transportCost (fun a b ↦ u a + v b) π = (∑ a, p a * u a) + ∑ b, q b * v b := by
  unfold transportCost
  simp only [mul_add, sum_add_distrib, ← sum_mul, hπ.2.1]
  congr 1
  rw [sum_comm]
  simp only [← sum_mul, hπ.2.2]

/-- Constant ground cost is multiplied by the actual transported mass. -/
theorem IsCoupling.transportCost_const (hπ : IsCoupling p q π) (k : ℝ) :
    transportCost (fun _ _ ↦ k) π = (∑ a, p a) * k := by
  simp only [transportCost, ← sum_mul, hπ.2.1]

/-- The feasible constant-cost problem has its expected value for either sign of the cost. -/
theorem optimalTransportCost_const (hfeas : ∃ π, IsCoupling p q π) (k : ℝ) :
    optimalTransportCost p q (fun _ _ ↦ k) = (∑ a, p a) * k := by
  obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling_of_feasible hfeas (fun _ _ ↦ k)
  rw [← hc, hπ.transportCost_const]

/-- A pointwise ground-cost perturbation bounds the cost of every actual coupling. -/
theorem IsCoupling.transportCost_le_add (hπ : IsCoupling p q π)
    {C D : α → β → ℝ} {ε : ℝ} (hCD : ∀ a b, C a b ≤ D a b + ε) :
    transportCost C π ≤ transportCost D π + (∑ a, p a) * ε := by
  calc
    _ ≤ transportCost (fun a b ↦ D a b + ε) π :=
      sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hCD a b) (hπ.1 a b)
    _ = _ := by simp only [transportCost, mul_add, sum_add_distrib, ← sum_mul, hπ.2.1]

/-- A one-sided cost perturbation bounds the optimal values using a constructed optimizer. -/
theorem optimalTransportCost_le_add (hfeas : ∃ π, IsCoupling p q π)
    {C D : α → β → ℝ} {ε : ℝ} (hCD : ∀ a b, C a b ≤ D a b + ε) :
    optimalTransportCost p q C ≤ optimalTransportCost p q D + (∑ a, p a) * ε := by
  obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling_of_feasible hfeas D
  exact (optimalTransportCost_le hπ C).trans
    ((hπ.transportCost_le_add hCD).trans_eq (by rw [hc]))

/-- Uniform ground-cost perturbations change the actual optimal transport value
by at most total mass times the perturbation, including zero total mass. -/
@[main_result, folklore]
theorem optimalTransportCost_perturbation (hfeas : ∃ π, IsCoupling p q π)
    {C D : α → β → ℝ} {ε : ℝ} (hCD : ∀ a b, |C a b - D a b| ≤ ε) :
    |optimalTransportCost p q C - optimalTransportCost p q D| ≤ (∑ a, p a) * ε := by
  have h₁ := optimalTransportCost_le_add hfeas (C := C) (D := D)
    (fun a b ↦ by linarith [(le_abs_self (C a b - D a b)).trans (hCD a b)])
  have h₂ := optimalTransportCost_le_add hfeas (C := D) (D := C)
    (fun a b ↦ by linarith [(neg_le_abs (C a b - D a b)).trans (hCD a b)])
  rw [abs_le]
  constructor <;> linarith

end OptimizationDynamics.Transport
