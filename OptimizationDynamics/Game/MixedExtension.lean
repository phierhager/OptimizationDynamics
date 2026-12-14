/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
public import OptimizationDynamics.Geometry.Simplex.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Mixed extensions of finite games

A *finite normal-form game* in loss form is a family of losses `ℓ i : (∀ j, A j) → ℝ` on pure
action profiles, with finite action sets `A i`. Its *mixed extension* lets player `i` choose a
probability vector `x i ∈ Δ(A i)` and charges the expected loss under the product distribution,

`expectedLoss ℓ i x = ∑ a, (∏ j, x j (a j)) * ℓ i a`.

The expected loss is multilinear: in the strategy of every single player it is a linear function,
`expectedLoss ℓ k (deviate x i y) = ∑ b, y b * expectedLoss ℓ k (deviate x i (Pi.single b 1))`.
Consequently a mixed profile is a Nash equilibrium if and only if no player can profit from a
*pure* deviation, and the mixed Nash equilibria are exactly the solutions of the variational
inequality of the game operator, whose `i`-th block is the *loss vector*
`b ↦ expectedLoss ℓ i (deviate x i (Pi.single b 1))`.

## Main definitions

* `Game.normalForm ℓ`: the pure game with losses `ℓ`, every action allowed.
* `Game.expectedLoss ℓ i x`: the expected loss of player `i` at the mixed profile `x`.
* `Game.mixedExtension ℓ`: the game on mixed strategies with the expected losses.
* `Game.pureStrategy a`: the mixed profile playing the pure profile `a`.
* `Game.lossVector ℓ i x`: the expected losses of player `i`'s pure actions against `x`.

## Main results

* `Game.expectedLoss_deviate`: multilinearity of the expected losses.
* `Game.isNashEquilibrium_mixedExtension_iff`: mixed Nash equilibria are the mixed profiles
  without profitable pure deviations.
* `Game.IsNashEquilibrium.lossVector_eq_of_ne_zero`: the indifference principle — every action
  in the support of an equilibrium strategy earns the equilibrium loss.
* `Game.isNashEquilibrium_mixedExtension_pureStrategy_iff`: pure equilibria are the mixed
  equilibria at pure profiles.
* `Game.isNashEquilibrium_mixedExtension_iff_isVISolution`: mixed Nash equilibria are the
  solutions of the variational inequality of the game operator.

## Implementation notes

Mixed strategies are the probability vectors `OptimizationDynamics.simplex (A i) ⊆ A i → ℝ` (mathlib
deprecated its set `stdSimplex` in favour of the type `Convexity.StdSimplex`, see
`OptimizationDynamics.simplex_eq_range_weights`).

## References

* [nash1951] for mixed extensions and mixed equilibria.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

/-! ### Mixed strategies -/

section Simplex

variable {A : Type*} [Fintype A] {p : A → ℝ}

theorem nonneg_of_mem_simplex (hp : p ∈ simplex A) (a : A) : 0 ≤ p a :=
  (mem_simplex.mp hp).1 a

theorem sum_eq_one_of_mem_simplex (hp : p ∈ simplex A) : ∑ a, p a = 1 :=
  (mem_simplex.mp hp).2

/-- Pure strategies are mixed strategies. -/
theorem single_mem_simplex [DecidableEq A] (a : A) : (Pi.single a 1 : A → ℝ) ∈ simplex A := by
  refine mem_simplex.mpr ⟨fun b ↦ ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> norm_num

end Simplex

/-! ### The mixed extension -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- The *pure* finite game with losses `ℓ`: every action profile is feasible. -/
def normalForm (ℓ : ι → (∀ j, A j) → ℝ) : Game ι A where
  strategies _ := Set.univ
  loss := ℓ

/-- The *expected loss* of player `i` at the mixed profile `x`:
`∑ a, (∏ j, x j (a j)) * ℓ i a`, the expectation of `ℓ i` under the product distribution. -/
def expectedLoss (ℓ : ι → (∀ j, A j) → ℝ) (i : ι) (x : ∀ j, A j → ℝ) : ℝ :=
  ∑ a, (∏ j, x j (a j)) * ℓ i a

/-- The *mixed extension* of the finite game with losses `ℓ`: player `i` chooses a mixed strategy
`x i ∈ simplex (A i)` and minimizes its expected loss. -/
def mixedExtension (ℓ : ι → (∀ j, A j) → ℝ) : Game ι (fun i ↦ A i → ℝ) where
  strategies i := simplex (A i)
  loss := expectedLoss ℓ

variable [∀ i, DecidableEq (A i)] (ℓ : ι → (∀ j, A j) → ℝ)

/-- The mixed profile playing the pure profile `a`. -/
def pureStrategy (a : ∀ i, A i) : ∀ i, A i → ℝ :=
  fun i ↦ Pi.single (a i) 1

/-- The *loss vector* of player `i` against `x`: the expected loss of each pure action `b` of
player `i` when the others play `x`. -/
def lossVector (i : ι) (x : ∀ j, A j → ℝ) (b : A i) : ℝ :=
  expectedLoss ℓ i (deviate x i (Pi.single b 1))

/-! #### Splitting a sum over profiles at one player -/

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem piSplitAt_symm_apply_self (i : ι) (b : A i) (r : ∀ j : {j // j ≠ i}, A j) :
    (Equiv.piSplitAt i A).symm (b, r) i = b := by
  simp

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem piSplitAt_symm_apply_of_ne (i : ι) (b : A i) (r : ∀ j : {j // j ≠ i}, A j) {j : ι}
    (h : j ≠ i) : (Equiv.piSplitAt i A).symm (b, r) j = r ⟨j, h⟩ := by
  simp [h]

omit [∀ i, DecidableEq (A i)] in
/-- A sum over pure profiles weighted by a product distribution, split at player `i`. -/
theorem sum_prod_mul_eq_sum_mul (x : ∀ j, A j → ℝ) (i : ι) (g : (∀ j, A j) → ℝ) :
    ∑ a, (∏ j, x j (a j)) * g a =
      ∑ b, x i b * ∑ r : (∀ j : {j // j ≠ i}, A j),
        (∏ j : {j // j ≠ i}, x j (r j)) * g ((Equiv.piSplitAt i A).symm (b, r)) := by
  rw [← (Equiv.piSplitAt i A).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitAt_symm_apply_self, mul_assoc]
  congr 2
  exact Fintype.prod_congr _ _ fun j ↦ by rw [piSplitAt_symm_apply_of_ne i b r j.2]

omit [∀ i, DecidableEq (A i)] in
/-- The expected loss after a deviation of player `i` to `y`, split at player `i`. -/
theorem expectedLoss_deviate_eq_sum_mul (k i : ι) (x : ∀ j, A j → ℝ) (y : A i → ℝ) :
    expectedLoss ℓ k (deviate x i y) =
      ∑ b, y b * ∑ r : (∀ j : {j // j ≠ i}, A j),
        (∏ j : {j // j ≠ i}, x j (r j)) * ℓ k ((Equiv.piSplitAt i A).symm (b, r)) := by
  rw [expectedLoss, sum_prod_mul_eq_sum_mul _ i]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [deviate_same]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  congr 1
  exact Fintype.prod_congr _ _ fun j ↦ by rw [deviate_of_ne _ j.2]

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
/-- Replacing player `i`'s action in a split profile. -/
theorem deviate_piSplitAt_symm (i : ι) (b c : A i) (r : ∀ j : {j // j ≠ i}, A j) :
    deviate ((Equiv.piSplitAt i A).symm (b, r)) i c = (Equiv.piSplitAt i A).symm (c, r) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · rw [deviate_of_ne _ h, piSplitAt_symm_apply_of_ne i b r h, piSplitAt_symm_apply_of_ne i c r h]

/-- **Multilinearity of the expected losses.** Each expected loss is linear in the strategy of
each single player: `expectedLoss ℓ k (deviate x i y) = ∑ b, y b * expectedLoss ℓ k
(deviate x i (Pi.single b 1))`. -/
theorem expectedLoss_deviate (k i : ι) (x : ∀ j, A j → ℝ) (y : A i → ℝ) :
    expectedLoss ℓ k (deviate x i y) =
      ∑ b, y b * expectedLoss ℓ k (deviate x i (Pi.single b 1)) := by
  rw [expectedLoss_deviate_eq_sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [expectedLoss_deviate_eq_sum_mul, sum_eq_single b]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

/-- The expected loss of player `i` after a deviation to `y` is `∑ b, y b * lossVector ℓ i x b`.
-/
theorem expectedLoss_deviate_eq_sum_mul_lossVector (i : ι) (x : ∀ j, A j → ℝ) (y : A i → ℝ) :
    expectedLoss ℓ i (deviate x i y) = ∑ b, y b * lossVector ℓ i x b :=
  expectedLoss_deviate ℓ i i x y

/-- The loss vector as a sum over the opponents' action profiles. -/
theorem lossVector_eq_sum (i : ι) (x : ∀ j, A j → ℝ) (c : A i) :
    lossVector ℓ i x c = ∑ r : (∀ j : {j // j ≠ i}, A j),
      (∏ j : {j // j ≠ i}, x j (r j)) * ℓ i ((Equiv.piSplitAt i A).symm (c, r)) := by
  rw [lossVector, expectedLoss_deviate_eq_sum_mul, sum_eq_single c]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The expected loss is the average of the loss vector under the own mixed strategy. -/
theorem expectedLoss_eq_sum_mul_lossVector (i : ι) (x : ∀ j, A j → ℝ) :
    expectedLoss ℓ i x = ∑ b, x i b * lossVector ℓ i x b := by
  conv_lhs => rw [← deviate_self x i]
  exact expectedLoss_deviate_eq_sum_mul_lossVector ℓ i x (x i)

/-- The loss vector of player `i` does not depend on player `i`'s own strategy. -/
@[simp]
theorem lossVector_deviate (i : ι) (x : ∀ j, A j → ℝ) (y : A i → ℝ) :
    lossVector ℓ i (deviate x i y) = lossVector ℓ i x := by
  ext b
  simp [lossVector, deviate, Function.update_idem]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
@[simp]
theorem pureStrategy_apply_apply (a : ∀ i, A i) (i : ι) (b : A i) :
    pureStrategy a i b = if b = a i then 1 else 0 := by
  simp [pureStrategy, Pi.single_apply]

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- The product weight of a pure profile is the indicator of that profile. -/
theorem prod_pureStrategy_apply (a b : ∀ i, A i) :
    ∏ j, pureStrategy a j (b j) = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst h
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    simp only [h, ite_false]
    exact prod_eq_zero (mem_univ j) (by simp [hj])

/-- At a pure profile, the expected loss is the loss of that profile. -/
@[simp]
theorem expectedLoss_pureStrategy (i : ι) (a : ∀ i, A i) :
    expectedLoss ℓ i (pureStrategy a) = ℓ i a := by
  rw [expectedLoss]
  simp only [prod_pureStrategy_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

omit [Fintype ι] [∀ i, Fintype (A i)] in
/-- A pure deviation from a pure profile is a pure profile. -/
theorem deviate_pureStrategy (a : ∀ i, A i) (i : ι) (b : A i) :
    deviate (pureStrategy a) i (Pi.single b 1) = pureStrategy (deviate a i b) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [pureStrategy]
  · simp [pureStrategy, deviate_of_ne _ h]

/-- The loss vector at a pure profile lists the losses of the pure deviations. -/
@[simp]
theorem lossVector_pureStrategy (i : ι) (a : ∀ i, A i) (b : A i) :
    lossVector ℓ i (pureStrategy a) b = ℓ i (deviate a i b) := by
  simp [lossVector, deviate_pureStrategy]

omit [∀ i, DecidableEq (A i)] in
theorem mem_profiles_mixedExtension {x : ∀ i, A i → ℝ} :
    x ∈ (mixedExtension ℓ).profiles ↔ ∀ i, x i ∈ simplex (A i) :=
  mem_profiles _

theorem pureStrategy_mem_profiles (a : ∀ i, A i) :
    pureStrategy a ∈ (mixedExtension ℓ).profiles :=
  (mem_profiles_mixedExtension ℓ).mpr fun i ↦ single_mem_simplex (a i)

/-! #### Equilibria of the mixed extension -/

variable {ℓ} {x : ∀ i, A i → ℝ}

/-- **Mixed equilibria are profiles without profitable pure deviations.** A mixed profile is a
Nash equilibrium of the mixed extension if and only if no player can lower its expected loss by
switching to a pure action. -/
@[main_result, folklore]
theorem isNashEquilibrium_mixedExtension_iff :
    (mixedExtension ℓ).IsNashEquilibrium x ↔
      (∀ i, x i ∈ simplex (A i)) ∧ ∀ i b, expectedLoss ℓ i x ≤ lossVector ℓ i x b := by
  refine ⟨fun h ↦ ⟨(mem_profiles_mixedExtension ℓ).mp h.1, fun i b ↦ ?_⟩, fun h ↦ ?_⟩
  · exact h.2 i _ (single_mem_simplex b)
  · refine ⟨(mem_profiles_mixedExtension ℓ).mpr h.1, fun i y hy ↦ ?_⟩
    change expectedLoss ℓ i x ≤ expectedLoss ℓ i (deviate x i y)
    rw [expectedLoss_deviate_eq_sum_mul_lossVector]
    calc expectedLoss ℓ i x = ∑ b, y b * expectedLoss ℓ i x := by
          rw [← sum_mul, sum_eq_one_of_mem_simplex hy, one_mul]
      _ ≤ ∑ b, y b * lossVector ℓ i x b :=
          sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h.2 i b)
            (nonneg_of_mem_simplex hy b)

/-- **Indifference principle.** At a mixed Nash equilibrium, every pure action played with
positive probability earns exactly the equilibrium loss. -/
@[main_result, folklore]
theorem IsNashEquilibrium.lossVector_eq_of_ne_zero (h : (mixedExtension ℓ).IsNashEquilibrium x)
    {i : ι} {b : A i} (hb : x i b ≠ 0) : lossVector ℓ i x b = expectedLoss ℓ i x := by
  rw [isNashEquilibrium_mixedExtension_iff] at h
  obtain ⟨hx, hle⟩ := h
  refine le_antisymm ?_ (hle i b)
  by_contra hlt
  push Not at hlt
  have hpos : 0 < x i b := lt_of_le_of_ne (nonneg_of_mem_simplex (hx i) b) (Ne.symm hb)
  have hstrict : ∑ c, x i c * expectedLoss ℓ i x < ∑ c, x i c * lossVector ℓ i x c :=
    sum_lt_sum (fun c _ ↦ mul_le_mul_of_nonneg_left (hle i c)
      (nonneg_of_mem_simplex (hx i) c)) ⟨b, mem_univ b, mul_lt_mul_of_pos_left hlt hpos⟩
  rw [← sum_mul, sum_eq_one_of_mem_simplex (hx i), one_mul,
    ← expectedLoss_eq_sum_mul_lossVector] at hstrict
  exact lt_irrefl _ hstrict

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem isNashEquilibrium_normalForm_iff {a : ∀ i, A i} :
    (normalForm ℓ).IsNashEquilibrium a ↔ ∀ i b, ℓ i a ≤ ℓ i (deviate a i b) := by
  simp [IsNashEquilibrium, normalForm, profiles]

/-- A pure profile is an equilibrium of the mixed extension if and only if it is an equilibrium
of the pure game. -/
theorem isNashEquilibrium_mixedExtension_pureStrategy_iff {a : ∀ i, A i} :
    (mixedExtension ℓ).IsNashEquilibrium (pureStrategy a) ↔ (normalForm ℓ).IsNashEquilibrium a := by
  rw [isNashEquilibrium_mixedExtension_iff, isNashEquilibrium_normalForm_iff]
  simp only [expectedLoss_pureStrategy, lossVector_pureStrategy]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ single_mem_simplex (a i), h⟩⟩

/-! #### The game operator of the mixed extension -/

/-- The loss vector of player `i` against `x`, as a continuous linear functional on player `i`'s
strategy space: `y ↦ ∑ b, y b * lossVector ℓ i x b`. -/
noncomputable def lossFunctional (ℓ : ι → (∀ j, A j) → ℝ) (i : ι) (x : ∀ j, A j → ℝ) :
    StrongDual ℝ (A i → ℝ) :=
  ∑ b, lossVector ℓ i x b • ContinuousLinearMap.proj b

theorem lossFunctional_apply (i : ι) (x : ∀ j, A j → ℝ) (y : A i → ℝ) :
    lossFunctional ℓ i x y = ∑ b, y b * lossVector ℓ i x b := by
  simp [lossFunctional, mul_comm]

theorem expectedLoss_deviate_eq_lossFunctional (i : ι) (x : ∀ j, A j → ℝ) :
    (fun y ↦ expectedLoss ℓ i (deviate x i y)) = lossFunctional ℓ i x := by
  funext y
  rw [lossFunctional_apply, expectedLoss_deviate_eq_sum_mul_lossVector]

/-- The individual gradient of player `i` in the mixed extension is the loss functional. -/
theorem individualGradient_mixedExtension (i : ι) (x : ∀ j, A j → ℝ) :
    (mixedExtension ℓ).individualGradient i x = lossFunctional ℓ i x := by
  change fderiv ℝ (fun y ↦ expectedLoss ℓ i (deviate x i y)) (x i) = _
  rw [expectedLoss_deviate_eq_lossFunctional]
  exact (lossFunctional ℓ i x).fderiv

/-- The game operator of the mixed extension pairs a direction with the loss vectors:
`operator x v = ∑ i, ∑ b, v i b * lossVector ℓ i x b`. -/
theorem operator_mixedExtension_apply (x v : ∀ j, A j → ℝ) :
    (mixedExtension ℓ).operator x v = ∑ i, ∑ b, v i b * lossVector ℓ i x b := by
  simp [operator_apply, individualGradient_mixedExtension, lossFunctional_apply]

omit [∀ i, DecidableEq (A i)] in
/-- **Mixed Nash equilibria solve the variational inequality of the game.** A mixed profile is a
Nash equilibrium of the mixed extension if and only if it solves the variational inequality of
the game operator `x ↦ (lossVector ℓ i x)_i` over the product of the simplices. -/
@[main_result, folklore]
theorem isNashEquilibrium_mixedExtension_iff_isVISolution :
    (mixedExtension ℓ).IsNashEquilibrium x ↔
      IsVISolution (mixedExtension ℓ).operator (mixedExtension ℓ).profiles x := by
  classical
  refine isNashEquilibrium_iff_isVISolution (fun i ↦ convex_simplex) (fun i ↦ ?_)
    (fun i ↦ ?_)
  · change ConvexOn ℝ (simplex (A i)) (fun y ↦ expectedLoss ℓ i (deviate x i y))
    rw [expectedLoss_deviate_eq_lossFunctional]
    exact (lossFunctional ℓ i x).toLinearMap.convexOn convex_simplex
  · change DifferentiableAt ℝ (fun y ↦ expectedLoss ℓ i (deviate x i y)) (x i)
    rw [expectedLoss_deviate_eq_lossFunctional]
    exact (lossFunctional ℓ i x).differentiableAt

end OptimizationDynamics.Game
