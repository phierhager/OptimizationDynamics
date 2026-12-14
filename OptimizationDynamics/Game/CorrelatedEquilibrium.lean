/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MixedExtension
import OptimizationDynamics.Meta.Provenance

/-!
# Correlated and coarse correlated equilibria of finite games

Let `ℓ i : (∀ j, A j) → ℝ` be the losses of a finite game. A probability distribution `μ` on
pure action profiles is a

* *correlated equilibrium* [aumann1974] if no player can lower its expected loss by applying a
  *swap* `φ : A i → A i` to the action recommended to it:
  `∑ a, μ a * ℓ i a ≤ ∑ a, μ a * ℓ i (deviate a i (φ (a i)))`;
* *coarse correlated equilibrium* if no player can lower its expected loss by committing to a
  fixed action `b` before seeing its recommendation:
  `∑ a, μ a * ℓ i a ≤ ∑ a, μ a * ℓ i (deviate a i b)`.

The `ε`-approximate versions allow a slack `ε`. Both conditions are linear in `μ`, which makes
them the natural limits of no-regret learning: the empirical distribution of play is an
`ε`-coarse correlated equilibrium if and only if the average external regret of every player is
at most `ε`, and an `ε`-correlated equilibrium if and only if the average swap regret is at most
`ε` [hart2000].

## Main definitions

* `Game.IsApproxCorrelatedEquilibrium ℓ ε μ`, `Game.IsCorrelatedEquilibrium ℓ μ`.
* `Game.IsApproxCoarseCorrelatedEquilibrium ℓ ε μ`, `Game.IsCoarseCorrelatedEquilibrium ℓ μ`.
* `Game.productDistribution x`: the product distribution `a ↦ ∏ j, x j (a j)` of a mixed profile.
* `Game.averageDistribution μ T`: the average `T⁻¹ ∑_{t < T} μ t` of a sequence of distributions.
* `Game.empiricalDistribution a T`: the empirical distribution of the points `a 0, …, a (T - 1)`.

## Main results

* `Game.IsCorrelatedEquilibrium.isCoarseCorrelatedEquilibrium`: correlated equilibria are coarse
  correlated equilibria.
* `Game.IsNashEquilibrium.isCorrelatedEquilibrium_productDistribution`: the product distribution
  of a mixed Nash equilibrium is a correlated equilibrium [aumann1974].
* `Game.isCoarseCorrelatedEquilibrium_productDistribution_iff`: for product distributions all
  three notions coincide with mixed Nash equilibrium.
* `Game.convex_setOfPred_isApproxCorrelatedEquilibrium`,
  `Game.convex_setOfPred_isApproxCoarseCorrelatedEquilibrium`: the equilibrium sets are convex.
* `Game.isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff`,
  `Game.isApproxCorrelatedEquilibrium_averageDistribution_iff`: the average distribution of play
  is an `ε`-(coarse) correlated equilibrium if and only if the cumulative external (swap) regret of
  every player is at most `ε T`;
  `Game.isApproxCoarseCorrelatedEquilibrium_empiricalDistribution_iff` is the case of realized
  pure play.

## References

* [aumann1974] for correlated equilibria.
* [hart2000] for the relation between conditional regret and correlated equilibria.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  (ℓ : ι → (∀ j, A j) → ℝ)

/-- `μ` is an *`ε`-correlated equilibrium*: a distribution on pure profiles such that no player
lowers its expected loss by more than `ε` by applying a swap `φ` to its recommendations. The slack
`ε` is per swap function (the swap-regret notion); it differs from the per-pair "correlated
`ε`-equilibrium" of [hart2000], in which every switch `j ↦ k` gains at most `ε` (per-pair `ε`
gives per-swap `|A i| ε`). The two notions agree for `ε = 0`. -/
def IsApproxCorrelatedEquilibrium (ε : ℝ) (μ : (∀ j, A j) → ℝ) : Prop :=
  μ ∈ simplex (∀ j, A j) ∧
    ∀ i (φ : A i → A i), ∑ a, μ a * ℓ i a ≤ ∑ a, μ a * ℓ i (deviate a i (φ (a i))) + ε

/-- `μ` is a *correlated equilibrium*: a distribution on pure profiles such that no player lowers
its expected loss by applying a swap `φ` to its recommendations. -/
def IsCorrelatedEquilibrium (μ : (∀ j, A j) → ℝ) : Prop :=
  μ ∈ simplex (∀ j, A j) ∧
    ∀ i (φ : A i → A i), ∑ a, μ a * ℓ i a ≤ ∑ a, μ a * ℓ i (deviate a i (φ (a i)))

/-- `μ` is an *`ε`-coarse correlated equilibrium*: a distribution on pure profiles such that no
player lowers its expected loss by more than `ε` by committing to a fixed action. -/
def IsApproxCoarseCorrelatedEquilibrium (ε : ℝ) (μ : (∀ j, A j) → ℝ) : Prop :=
  μ ∈ simplex (∀ j, A j) ∧
    ∀ i (b : A i), ∑ a, μ a * ℓ i a ≤ ∑ a, μ a * ℓ i (deviate a i b) + ε

/-- `μ` is a *coarse correlated equilibrium*: a distribution on pure profiles such that no player
lowers its expected loss by committing to a fixed action. -/
def IsCoarseCorrelatedEquilibrium (μ : (∀ j, A j) → ℝ) : Prop :=
  μ ∈ simplex (∀ j, A j) ∧
    ∀ i (b : A i), ∑ a, μ a * ℓ i a ≤ ∑ a, μ a * ℓ i (deviate a i b)

variable {ℓ} {μ : (∀ j, A j) → ℝ} {ε ε' : ℝ}

theorem isApproxCorrelatedEquilibrium_zero_iff :
    IsApproxCorrelatedEquilibrium ℓ 0 μ ↔ IsCorrelatedEquilibrium ℓ μ := by
  simp [IsApproxCorrelatedEquilibrium, IsCorrelatedEquilibrium]

theorem isApproxCoarseCorrelatedEquilibrium_zero_iff :
    IsApproxCoarseCorrelatedEquilibrium ℓ 0 μ ↔ IsCoarseCorrelatedEquilibrium ℓ μ := by
  simp [IsApproxCoarseCorrelatedEquilibrium, IsCoarseCorrelatedEquilibrium]

theorem IsApproxCorrelatedEquilibrium.mono (h : IsApproxCorrelatedEquilibrium ℓ ε μ)
    (hε : ε ≤ ε') : IsApproxCorrelatedEquilibrium ℓ ε' μ :=
  ⟨h.1, fun i φ ↦ (h.2 i φ).trans (by linarith)⟩

theorem IsApproxCoarseCorrelatedEquilibrium.mono (h : IsApproxCoarseCorrelatedEquilibrium ℓ ε μ)
    (hε : ε ≤ ε') : IsApproxCoarseCorrelatedEquilibrium ℓ ε' μ :=
  ⟨h.1, fun i b ↦ (h.2 i b).trans (by linarith)⟩

/-- Every `ε`-correlated equilibrium is an `ε`-coarse correlated equilibrium: committing to `b`
is the constant swap. -/
theorem IsApproxCorrelatedEquilibrium.isApproxCoarseCorrelatedEquilibrium
    (h : IsApproxCorrelatedEquilibrium ℓ ε μ) : IsApproxCoarseCorrelatedEquilibrium ℓ ε μ :=
  ⟨h.1, fun i b ↦ h.2 i fun _ ↦ b⟩

/-- Every correlated equilibrium is a coarse correlated equilibrium. -/
theorem IsCorrelatedEquilibrium.isCoarseCorrelatedEquilibrium (h : IsCorrelatedEquilibrium ℓ μ) :
    IsCoarseCorrelatedEquilibrium ℓ μ :=
  ⟨h.1, fun i b ↦ h.2 i fun _ ↦ b⟩

/-- **Pairwise form of correlated equilibrium** ([hart2000], Section 2, Definition): `μ` is a
correlated equilibrium if and only if, for every player `i` and actions `j, k`, switching from `j`
to `k` whenever `j` is recommended does not lower the expected loss. It differs from the source
only in being stated for losses `ℓ = -u`. -/
@[cite hart2000 "Section 2, Definition" (relation := adapted)]
theorem isCorrelatedEquilibrium_iff_forall_sum_ite [∀ i, DecidableEq (A i)] :
    IsCorrelatedEquilibrium ℓ μ ↔ μ ∈ simplex (∀ j, A j) ∧
      ∀ i (j k : A i), 0 ≤ ∑ a, if a i = j then μ a * (ℓ i (deviate a i k) - ℓ i a) else 0 := by
  have key : ∀ i (φ : A i → A i), ∑ a, μ a * ℓ i (deviate a i (φ (a i))) - ∑ a, μ a * ℓ i a =
      ∑ j, ∑ a, if a i = j then μ a * (ℓ i (deviate a i (φ j)) - ℓ i a) else 0 := by
    intro i φ
    rw [← sum_sub_distrib, sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [sum_ite_eq, mem_univ, ite_true, mul_sub]
  refine and_congr_right fun _ ↦ ⟨fun h i j k ↦ ?_, fun h i φ ↦ ?_⟩
  · have hφ := h i (fun b ↦ if b = j then k else b)
    have e := key i (fun b ↦ if b = j then k else b)
    rw [sum_eq_single j (fun j' _ hj' ↦ ?_) (by simp)] at e
    · simp only [ite_true] at e
      linarith
    · refine sum_eq_zero fun a _ ↦ ?_
      by_cases ha : a i = j'
      · subst ha
        simp [hj']
      · simp [ha]
  · have := key i φ
    have hnn : 0 ≤ ∑ j, ∑ a, if a i = j then μ a * (ℓ i (deviate a i (φ j)) - ℓ i a) else 0 :=
      sum_nonneg fun j _ ↦ h i j (φ j)
    linarith

/-! ### Product distributions -/

/-- The *product distribution* of a mixed profile: `a ↦ ∏ j, x j (a j)`. -/
def productDistribution (x : ∀ j, A j → ℝ) (a : ∀ j, A j) : ℝ :=
  ∏ j, x j (a j)

/-- The product distribution of mixed strategies is a distribution. -/
theorem productDistribution_mem {x : ∀ j, A j → ℝ} (hx : ∀ j, x j ∈ simplex (A j)) :
    productDistribution x ∈ simplex (∀ j, A j) := by
  rw [mem_simplex]
  refine ⟨fun a ↦ prod_nonneg fun j _ ↦ nonneg_of_mem_simplex (hx j) (a j), ?_⟩
  have h := (prod_univ_sum (fun j ↦ (univ : Finset (A j))) fun j b ↦ x j b).symm
  simp only [Fintype.piFinset_univ] at h
  simp only [productDistribution, h, sum_eq_one_of_mem_simplex (hx _), prod_const_one]

/-- Under a product distribution, a swap `φ` of player `i` earns the `x i`-average of the loss
vector at the swapped actions. -/
theorem sum_productDistribution_mul_deviate [∀ i, DecidableEq (A i)] (x : ∀ j, A j → ℝ) (i : ι)
    (φ : A i → A i) :
    ∑ a, productDistribution x a * ℓ i (deviate a i (φ (a i))) =
      ∑ b, x i b * lossVector ℓ i x (φ b) := by
  simp only [productDistribution]
  rw [sum_prod_mul_eq_sum_mul x i]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [lossVector_eq_sum]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [piSplitAt_symm_apply_self, deviate_piSplitAt_symm]

/-- Under a product distribution, player `i`'s expected loss is its mixed expected loss. -/
theorem sum_productDistribution_mul (x : ∀ j, A j → ℝ) (i : ι) :
    ∑ a, productDistribution x a * ℓ i a = expectedLoss ℓ i x := rfl

/-- **The product distribution of a mixed Nash equilibrium is a correlated equilibrium**
([aumann1974]; remark after the definition in [hart2000], Section 2). It differs from the
source only in being stated for losses `ℓ = -u`. -/
@[main_result, cite hart2000 "Section 2" (relation := adapted)]
theorem IsNashEquilibrium.isCorrelatedEquilibrium_productDistribution {x : ∀ j, A j → ℝ}
    (h : (mixedExtension ℓ).IsNashEquilibrium x) :
    IsCorrelatedEquilibrium ℓ (productDistribution x) := by
  classical
  rw [isNashEquilibrium_mixedExtension_iff] at h
  refine ⟨productDistribution_mem h.1, fun i φ ↦ ?_⟩
  rw [sum_productDistribution_mul, sum_productDistribution_mul_deviate]
  calc expectedLoss ℓ i x = ∑ b, x i b * expectedLoss ℓ i x := by
        rw [← sum_mul, sum_eq_one_of_mem_simplex (h.1 i), one_mul]
    _ ≤ ∑ b, x i b * lossVector ℓ i x (φ b) :=
        sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h.2 i (φ b))
          (nonneg_of_mem_simplex (h.1 i) b)

/-- **For product distributions the equilibrium notions coincide.** The product distribution of a
profile of mixed strategies is a coarse correlated equilibrium if and only if the profile is a
Nash equilibrium of the mixed extension. -/
theorem isCoarseCorrelatedEquilibrium_productDistribution_iff {x : ∀ j, A j → ℝ}
    (hx : ∀ j, x j ∈ simplex (A j)) :
    IsCoarseCorrelatedEquilibrium ℓ (productDistribution x) ↔
      (mixedExtension ℓ).IsNashEquilibrium x := by
  classical
  refine ⟨fun h ↦ isNashEquilibrium_mixedExtension_iff.mpr ⟨hx, fun i b ↦ ?_⟩,
    fun h ↦ h.isCorrelatedEquilibrium_productDistribution.isCoarseCorrelatedEquilibrium⟩
  have := h.2 i b
  rwa [sum_productDistribution_mul, sum_productDistribution_mul_deviate (φ := fun _ ↦ b),
    ← sum_mul, sum_eq_one_of_mem_simplex (hx i), one_mul] at this

/-- For product distributions, correlated equilibrium is mixed Nash equilibrium. -/
theorem isCorrelatedEquilibrium_productDistribution_iff {x : ∀ j, A j → ℝ}
    (hx : ∀ j, x j ∈ simplex (A j)) :
    IsCorrelatedEquilibrium ℓ (productDistribution x) ↔
      (mixedExtension ℓ).IsNashEquilibrium x :=
  ⟨fun h ↦ (isCoarseCorrelatedEquilibrium_productDistribution_iff hx).mp
    h.isCoarseCorrelatedEquilibrium, fun h ↦ h.isCorrelatedEquilibrium_productDistribution⟩

/-! ### Convexity of the equilibrium sets -/

/-- The `ε`-correlated equilibria form a convex set. -/
theorem convex_setOfPred_isApproxCorrelatedEquilibrium (ε : ℝ) :
    Convex ℝ {μ | IsApproxCorrelatedEquilibrium ℓ ε μ} := by
  intro μ hμ ν hν s t hs ht hst
  refine ⟨convex_simplex hμ.1 hν.1 hs ht hst, fun i φ ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hμ.2 i φ) hs
  have h2 := mul_le_mul_of_nonneg_left (hν.2 i φ) ht
  have e : ∀ g : (∀ j, A j) → ℝ, ∑ a, (s • μ + t • ν) a * g a =
      s * ∑ a, μ a * g a + t * ∑ a, ν a * g a := fun g ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
      mul_assoc]
  rw [e, e]
  rw [mul_add] at h1 h2
  have hε : s * ε + t * ε = ε := by rw [← add_mul, hst, one_mul]
  linarith

@[deprecated (since := "2026-10-06")] alias convex_setOf_isApproxCorrelatedEquilibrium :=
  convex_setOfPred_isApproxCorrelatedEquilibrium

/-- The `ε`-coarse correlated equilibria form a convex set. -/
theorem convex_setOfPred_isApproxCoarseCorrelatedEquilibrium (ε : ℝ) :
    Convex ℝ {μ | IsApproxCoarseCorrelatedEquilibrium ℓ ε μ} := by
  intro μ hμ ν hν s t hs ht hst
  refine ⟨convex_simplex hμ.1 hν.1 hs ht hst, fun i b ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hμ.2 i b) hs
  have h2 := mul_le_mul_of_nonneg_left (hν.2 i b) ht
  have e : ∀ g : (∀ j, A j) → ℝ, ∑ a, (s • μ + t • ν) a * g a =
      s * ∑ a, μ a * g a + t * ∑ a, ν a * g a := fun g ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
      mul_assoc]
  rw [e, e]
  rw [mul_add] at h1 h2
  have hε : s * ε + t * ε = ε := by rw [← add_mul, hst, one_mul]
  linarith

@[deprecated (since := "2026-10-06")] alias convex_setOf_isApproxCoarseCorrelatedEquilibrium :=
  convex_setOfPred_isApproxCoarseCorrelatedEquilibrium

/-! ### No regret and correlated equilibria -/

section Average

variable {X : Type*}

/-- The *average* `T⁻¹ ∑_{t < T} μ t` of a sequence of distributions on a finite set. -/
noncomputable def averageDistribution (μ : ℕ → X → ℝ) (T : ℕ) (a : X) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ range T, μ t a

/-- The *empirical distribution* of the points `a 0, …, a (T - 1)`. -/
noncomputable def empiricalDistribution [DecidableEq X] (a : ℕ → X) (T : ℕ) : X → ℝ :=
  averageDistribution (fun t ↦ Pi.single (a t) 1) T

/-- The average of distributions is a distribution. -/
theorem averageDistribution_mem [Fintype X] {μ : ℕ → X → ℝ} (hμ : ∀ t, μ t ∈ simplex X)
    {T : ℕ} (hT : 0 < T) : averageDistribution μ T ∈ simplex X := by
  rw [mem_simplex]
  refine ⟨fun a ↦ mul_nonneg (by positivity)
    (sum_nonneg fun t _ ↦ nonneg_of_mem_simplex (hμ t) a), ?_⟩
  simp only [averageDistribution, ← mul_sum]
  rw [sum_comm]
  simp only [sum_eq_one_of_mem_simplex (hμ _), sum_const, card_range, nsmul_eq_mul,
    mul_one]
  field_simp

/-- Expectations under the average distribution are averages of expectations. -/
theorem sum_averageDistribution_mul [Fintype X] (μ : ℕ → X → ℝ) (T : ℕ) (g : X → ℝ) :
    ∑ a, averageDistribution μ T a * g a = (T : ℝ)⁻¹ * ∑ t ∈ range T, ∑ a, μ t a * g a := by
  simp only [averageDistribution, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]

/-- Expectations under the empirical distribution are time averages. -/
theorem sum_empiricalDistribution_mul [Fintype X] [DecidableEq X] (a : ℕ → X) (T : ℕ)
    (g : X → ℝ) :
    ∑ p, empiricalDistribution a T p * g p = (T : ℝ)⁻¹ * ∑ t ∈ range T, g (a t) := by
  rw [empiricalDistribution, sum_averageDistribution_mul]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  simp [Pi.single_apply]

theorem empiricalDistribution_mem [Fintype X] [DecidableEq X] (a : ℕ → X) {T : ℕ} (hT : 0 < T) :
    empiricalDistribution a T ∈ simplex X :=
  averageDistribution_mem (fun t ↦ single_mem_simplex (a t)) hT

end Average

/-- **No external regret is coarse correlated equilibrium.** For `T > 0` distributions `μ t` on
pure profiles, the average distribution is an `ε`-coarse correlated equilibrium if and only if
for every player `i` and every action `b` the cumulative expected regret of not having played `b`
is at most `ε T`. This is the standard link between Hannan consistency and coarse correlated
equilibria (cf. the conditional version of [hart2000], Section 3), as an exact identity at every
horizon. -/
@[main_result, folklore]
theorem isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff {μ : ℕ → (∀ j, A j) → ℝ}
    (hμ : ∀ t, μ t ∈ simplex (∀ j, A j)) {T : ℕ} (hT : 0 < T) :
    IsApproxCoarseCorrelatedEquilibrium ℓ ε (averageDistribution μ T) ↔
      ∀ i (b : A i), ∑ t ∈ range T, ∑ a, μ t a * (ℓ i a - ℓ i (deviate a i b)) ≤ ε * T := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  simp only [IsApproxCoarseCorrelatedEquilibrium, averageDistribution_mem hμ hT, true_and,
    sum_averageDistribution_mul, mul_sub, sum_sub_distrib]
  refine forall₂_congr fun i b ↦ ?_
  rw [← sub_le_iff_le_add', ← mul_sub, inv_mul_le_iff₀ hT', mul_comm]

/-- **No swap regret is correlated equilibrium.** For `T > 0` distributions `μ t` on pure
profiles, the average distribution is an `ε`-correlated equilibrium if and only if for every
player `i` and every swap `φ` the cumulative expected regret of not having applied `φ` is at most
`ε T`. This is the finite-horizon form of the Proposition of [hart2000], Section 3, which
characterizes convergence of the empirical distributions to the correlated `ε`-equilibria by
`limsup` of the regrets. It differs from the source in three respects: the slack `ε` bounds the
regret of every swap `φ : A i → A i` rather than of every pairwise switch `j ↦ k` (the two agree
for `ε = 0`, see `isCorrelatedEquilibrium_iff_forall_sum_ite`), the statement is an exact identity
at every horizon `T`, and mixed play `μ t` is allowed. -/
@[main_result, cite hart2000 "Section 3, Proposition" (relation := adapted)]
theorem isApproxCorrelatedEquilibrium_averageDistribution_iff {μ : ℕ → (∀ j, A j) → ℝ}
    (hμ : ∀ t, μ t ∈ simplex (∀ j, A j)) {T : ℕ} (hT : 0 < T) :
    IsApproxCorrelatedEquilibrium ℓ ε (averageDistribution μ T) ↔
      ∀ i (φ : A i → A i),
        ∑ t ∈ range T, ∑ a, μ t a * (ℓ i a - ℓ i (deviate a i (φ (a i)))) ≤ ε * T := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  simp only [IsApproxCorrelatedEquilibrium, averageDistribution_mem hμ hT, true_and,
    sum_averageDistribution_mul, mul_sub, sum_sub_distrib]
  refine forall₂_congr fun i φ ↦ ?_
  rw [← sub_le_iff_le_add', ← mul_sub, inv_mul_le_iff₀ hT', mul_comm]

/-- **Realized play.** For `T > 0`, the empirical distribution of the pure profiles
`a 0, …, a (T - 1)` is an `ε`-coarse correlated equilibrium if and only if every player's external
regret `∑_{t < T} (ℓ i (a t) - ℓ i (deviate (a t) i b))` is at most `ε T` for every action `b`. -/
theorem isApproxCoarseCorrelatedEquilibrium_empiricalDistribution_iff [∀ i, DecidableEq (A i)]
    (a : ℕ → ∀ j, A j)
    {T : ℕ} (hT : 0 < T) :
    IsApproxCoarseCorrelatedEquilibrium ℓ ε (empiricalDistribution a T) ↔
      ∀ i (b : A i), ∑ t ∈ range T, (ℓ i (a t) - ℓ i (deviate (a t) i b)) ≤ ε * T := by
  rw [empiricalDistribution, isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff
    (fun t ↦ single_mem_simplex (a t)) hT]
  refine forall₂_congr fun i b ↦ ?_
  rw [sum_congr rfl fun t _ ↦ ?_]
  simp [Pi.single_apply]

/-- **Realized play, swap regret.** For `T > 0`, the empirical distribution of the pure profiles
`a 0, …, a (T - 1)` is an `ε`-correlated equilibrium if and only if every player's swap regret
`∑_{t < T} (ℓ i (a t) - ℓ i (deviate (a t) i (φ (a t i))))` is at most `ε T` for every swap `φ`. -/
theorem isApproxCorrelatedEquilibrium_empiricalDistribution_iff [∀ i, DecidableEq (A i)]
    (a : ℕ → ∀ j, A j)
    {T : ℕ} (hT : 0 < T) :
    IsApproxCorrelatedEquilibrium ℓ ε (empiricalDistribution a T) ↔
      ∀ i (φ : A i → A i),
        ∑ t ∈ range T, (ℓ i (a t) - ℓ i (deviate (a t) i (φ (a t i)))) ≤ ε * T := by
  rw [empiricalDistribution, isApproxCorrelatedEquilibrium_averageDistribution_iff
    (fun t ↦ single_mem_simplex (a t)) hT]
  refine forall₂_congr fun i φ ↦ ?_
  rw [sum_congr rfl fun t _ ↦ ?_]
  simp [Pi.single_apply]

end OptimizationDynamics.Game
