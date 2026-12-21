/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.NashExistence
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Logit
public import OptimizationDynamics.Game.Stochastic.Basic
import OptimizationDynamics.Game.ContinuousExistence
import OptimizationDynamics.Game.EquilibriumExistence
import OptimizationDynamics.Game.Stochastic.Existence

/-!
# Equilibrium existence taxonomy (`27.12`)

Classifies the library's equilibrium existence theorems into a structured hierarchy connecting
finite normal-form games, correlated / coarse correlated equilibria, quantal-response equilibria,
infinite-dimensional TVS convex games, and discounted stochastic games:

1. `EquilibriumClass` and `ExistenceAssumptionProfile`: machine-readable taxonomy of equilibrium
   concepts and their minimal structural hypotheses (finite vs compact convex TVS vs dynamic).
2. `finite_equilibrium_existence_chain`: composes `exists_isNashEquilibrium_mixedExtension`,
   `exists_isCorrelatedEquilibrium`, `exists_isCoarseCorrelatedEquilibrium`, and
   `exists_isLogitQRE` into a single unified finite-game existence hierarchy.
3. `ce_strictly_larger_than_product_nash`: explicit 2×2 coordination game where the symmetric
   correlated equilibrium `μ = (1/2) δ_{(0,0)} + (1/2) δ_{(1,1)}` is a valid correlated (and
   coarse correlated) equilibrium yet is **not** a product distribution of any mixed profile.
4. `tvs_convex_nash_subsumes_finite_mixed`: proves that the finite mixed-Nash existence theorem
   follows directly by applying the infinite-dimensional TVS convex-game theorem
   `exists_isNashEquilibrium_of_convexOn` to `mixedExtension ℓ`.
5. `markov_perfect_subsumes_stage_nash`: for any single-state (`S = Unit`) `FiniteMarkovGame`,
   a stationary Markov-perfect equilibrium exists by `exists_isMarkovPerfect` and induces an
   exact mixed Nash equilibrium of the stage game `G.cost ()`.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Unification

open OptimizationDynamics.Game

/-- Canonical equilibrium existence classes formalized across the library (`27.12`). -/
inductive EquilibriumClass where
  | mixedNashFinite
  | correlatedFinite
  | coarseCorrelatedFinite
  | logitQREFinite
  | pureTVSConvex
  | pureFinDimQuasiconvex
  | markovPerfectFinite
  deriving DecidableEq, Repr, Inhabited

/-- Structural assumption profile associated with each equilibrium existence class. -/
structure ExistenceAssumptionProfile where
  /-- Requires finite player set. -/
  finitePlayers : Bool
  /-- Requires finite pure action sets. -/
  finiteActions : Bool
  /-- Requires compactness and convexity of strategy sets. -/
  compactConvexStrategies : Bool
  /-- Requires positive temperature regularization `τ > 0`. -/
  requiresTemperature : Bool
  /-- Models dynamic state transitions with discount factor `< 1`. -/
  dynamicDiscounted : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Canonical assumption profile for each `EquilibriumClass`. -/
def EquilibriumClass.assumptions : EquilibriumClass → ExistenceAssumptionProfile
  | .mixedNashFinite => ⟨true, true, true, false, false⟩
  | .correlatedFinite => ⟨true, true, true, false, false⟩
  | .coarseCorrelatedFinite => ⟨true, true, true, false, false⟩
  | .logitQREFinite => ⟨true, true, true, true, false⟩
  | .pureTVSConvex => ⟨true, false, true, false, false⟩
  | .pureFinDimQuasiconvex => ⟨true, false, true, false, false⟩
  | .markovPerfectFinite => ⟨true, true, true, false, true⟩

/-- **Unified finite-game equilibrium existence chain (`27.12`, `[nash1951]`, `[aumann1974]`,
`[mckelvey1995]`).**
Every finite normal-form game `ℓ` admits:
1. a mixed Nash equilibrium `x` whose product law `productDistribution x` is a correlated
   equilibrium and a coarse correlated equilibrium, and
2. a logit quantal-response equilibrium at every positive temperature `τ > 0`.
This differs from `[nash1951]` by bundling the exact inclusion chain
`mixed Nash → product CE → CCE` together with positive-temperature QRE existence. -/
@[main_result, cite nash1951 "Equilibrium points in n-person games" (relation := adapted)]
theorem finite_equilibrium_existence_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) :
    (∃ x, (mixedExtension ℓ).IsNashEquilibrium x ∧
      IsCorrelatedEquilibrium ℓ (productDistribution x) ∧
      IsCoarseCorrelatedEquilibrium ℓ (productDistribution x)) ∧
    (∀ τ : ℝ, 0 < τ → ∃ x, IsLogitQRE ℓ τ x) := by
  refine ⟨?_, fun τ hτ ↦ exists_isLogitQRE ℓ hτ⟩
  obtain ⟨x, hx⟩ := exists_isNashEquilibrium_mixedExtension ℓ
  have hce : IsCorrelatedEquilibrium ℓ (productDistribution x) :=
    hx.isCorrelatedEquilibrium_productDistribution
  exact ⟨x, hx, hce, hce.isCoarseCorrelatedEquilibrium⟩

/-- Two-player coordination (Battle-of-the-Sexes) loss matrix witnessing strict inclusion
`product Nash ⊊ CE ⊆ CCE`. -/
def coordGameLoss : Fin 2 → (Fin 2 → Fin 2) → ℝ
  | 0, a => match a 0, a 1 with
    | 0, 0 => -2
    | 1, 1 => -1
    | _, _ => 0
  | 1, a => match a 0, a 1 with
    | 0, 0 => -1
    | 1, 1 => -2
    | _, _ => 0

/-- **Strict inclusion of product Nash laws inside correlated equilibria (`27.12`,
`[aumann1974]`).**
In the 2×2 Battle-of-the-Sexes game `coordGameLoss`, the symmetric mixture
`μ = (1/2) δ_{(0,0)} + (1/2) δ_{(1,1)}` is a valid correlated equilibrium (and therefore a coarse
correlated equilibrium) that cannot be written as `productDistribution x` for any mixed strategy
profile `x`. This differs from `[aumann1974]` by giving an explicit verified non-product witness
directly on the repository's `IsCorrelatedEquilibrium` predicate. -/
@[main_result, cite aumann1974 "Subjectivity and correlation in randomized strategies"
  (relation := adapted)]
theorem ce_strictly_larger_than_product_nash :
    let μ : (Fin 2 → Fin 2) → ℝ :=
      fun a ↦ if a 0 = a 1 then (1 / 2 : ℝ) else 0
    IsCorrelatedEquilibrium coordGameLoss μ ∧
      IsCoarseCorrelatedEquilibrium coordGameLoss μ ∧
      ∀ x : ∀ _ : Fin 2, Fin 2 → ℝ, μ ≠ productDistribution x := by
  intro μ
  have hsimp : μ ∈ simplex (Fin 2 → Fin 2) := by
    refine ⟨fun a ↦ by dsimp only [μ]; split_ifs <;> norm_num, ?_⟩
    have hsum : ∑ a : Fin 2 → Fin 2, μ a =
        μ ![0, 0] + μ ![0, 1] + μ ![1, 0] + μ ![1, 1] := by
      have heq : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
        decide
      rw [heq]; simp [Finset.sum_insert, add_assoc]
    rw [hsum]
    simp [μ]
    norm_num
  have hce : IsCorrelatedEquilibrium coordGameLoss μ := by
    have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
      decide
    refine ⟨hsimp, fun i φ ↦ ?_⟩
    have h0 : φ 0 = 0 ∨ φ 0 = 1 := by generalize φ 0 = c; fin_cases c <;> simp
    have h1 : φ 1 = 0 ∨ φ 1 = 1 := by generalize φ 1 = c; fin_cases c <;> simp
    fin_cases i
    · change ∑ a : Fin 2 → Fin 2, μ a * coordGameLoss 0 a ≤
        ∑ a : Fin 2 → Fin 2, μ a * coordGameLoss 0 (deviate a 0 (φ (a 0)))
      rw [huniv]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        show (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
        show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] by decide,
        show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
        show (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] by decide,
        show (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
        show (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
        or_self, not_false_eq_true, μ, deviate]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        (simp [coordGameLoss, h0, h1]; try norm_num)
    · change ∑ a : Fin 2 → Fin 2, μ a * coordGameLoss 1 a ≤
        ∑ a : Fin 2 → Fin 2, μ a * coordGameLoss 1 (deviate a 1 (φ (a 1)))
      rw [huniv]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        show (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
        show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] by decide,
        show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
        show (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] by decide,
        show (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
        show (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
        or_self, not_false_eq_true, μ, deviate]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        (simp [coordGameLoss, h0, h1]; try norm_num)
  have hnot_prod : ∀ x : ∀ _ : Fin 2, Fin 2 → ℝ, μ ≠ productDistribution x := by
    intro x hxeq
    have h00 : (1 / 2 : ℝ) = x 0 0 * x 1 0 := by
      have := congrFun hxeq ![0, 0]
      simpa [μ, productDistribution, Fin.prod_univ_two] using this
    have h11 : (1 / 2 : ℝ) = x 0 1 * x 1 1 := by
      have := congrFun hxeq ![1, 1]
      simpa [μ, productDistribution, Fin.prod_univ_two] using this
    have h01 : (0 : ℝ) = x 0 0 * x 1 1 := by
      have := congrFun hxeq ![0, 1]
      simpa [μ, productDistribution, Fin.prod_univ_two] using this
    have h10 : (0 : ℝ) = x 0 1 * x 1 0 := by
      have := congrFun hxeq ![1, 0]
      simpa [μ, productDistribution, Fin.prod_univ_two] using this
    have hprod : ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 0 := by
      calc (1 / 2 : ℝ) * (1 / 2 : ℝ)
          = (x 0 0 * x 1 0) * (x 0 1 * x 1 1) := by rw [← h00, ← h11]
        _ = (x 0 0 * x 1 1) * (x 0 1 * x 1 0) := by ring
        _ = 0 * 0 := by rw [← h01, ← h10]
        _ = 0 := by norm_num
    norm_num at hprod
  exact ⟨hce, hce.isCoarseCorrelatedEquilibrium, hnot_prod⟩

/-- **TVS convex-game Nash existence subsumes finite mixed-Nash existence (`27.12`,
`[nash1951]`).**
Applying the infinite-dimensional TVS convex-game theorem `exists_isNashEquilibrium_of_convexOn`
to `mixedExtension ℓ` recovers a mixed Nash equilibrium of any finite game `ℓ` directly from
Ky Fan's minimax inequality on compact simplexes. This differs from `[nash1951]` by deriving
mixed Nash existence directly as a special case of `exists_isNashEquilibrium_of_convexOn`. -/
@[main_result, cite nash1951 "Equilibrium points in n-person games" (relation := adapted)]
theorem tvs_convex_nash_subsumes_finite_mixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) :
    ∃ x, (mixedExtension ℓ).IsNashEquilibrium x := by
  classical
  refine exists_isNashEquilibrium_of_convexOn (mixedExtension ℓ)
    (fun i ↦ convex_simplex)
    (fun i ↦ isCompact_simplex)
    (fun i ↦ ⟨simplexBarycenter (A i), simplexBarycenter_mem_simplex⟩)
    (fun i ↦ (continuous_finsetSum _ fun a _ ↦
      (continuous_finsetProd _ fun j _ ↦
        (continuous_apply (a j)).comp (continuous_apply j)).mul continuous_const).continuousOn)
    (fun x _ i ↦ ?_)
  refine ⟨convex_simplex, fun u _ v _ a b _ _ _ ↦ ?_⟩
  change expectedLoss ℓ i (deviate x i (a • u + b • v)) ≤
    a * expectedLoss ℓ i (deviate x i u) + b * expectedLoss ℓ i (deviate x i v)
  simp_rw [expectedLoss_deviate_eq_sum_mul_lossVector]
  have hsum : ∑ k : A i, (a • u + b • v) k * lossVector ℓ i x k =
      a * ∑ k : A i, u k * lossVector ℓ i x k + b * ∑ k : A i, v k * lossVector ℓ i x k := by
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  exact hsum.le

/-- **Markov-perfect existence subsumes finite stage-game Nash existence (`27.12`,
`[fink1964]`).**
For any single-state (`S = Unit`) `FiniteMarkovGame`, `exists_isMarkovPerfect` yields a
stationary Markov-perfect profile whose value-weighted stage profile is a mixed Nash equilibrium
of the one-stage game `G.cost ()`. This differs from `[fink1964]` by explicitly projecting the
constructed Markov-perfect policy onto the static Nash equilibrium interface. -/
@[main_result, cite fink1964 "Theorem 2, equilibrium in stochastic games" (relation := adapted)]
theorem markov_perfect_subsumes_stage_nash {I : Type*} {A : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : OptimizationDynamics.FiniteMarkovGame I Unit A) :
    ∃ π : OptimizationDynamics.FiniteMarkovGame.PolicyProfile (S := Unit) (A := A),
      G.IsMarkovPerfect π ∧
      (mixedExtension (fun i ↦ G.cost i ())).IsNashEquilibrium
        (OptimizationDynamics.FiniteMarkovGame.mixedAt π ()) := by
  obtain ⟨π, hπ⟩ := G.exists_isMarkovPerfect
  have hval : ∀ (ρ : OptimizationDynamics.FiniteMarkovGame.PolicyProfile (S := Unit) (A := A))
      (i : I),
      G.playerValue ρ i () =
        expectedLoss (fun j ↦ G.cost j ()) i
          (OptimizationDynamics.FiniteMarkovGame.mixedAt ρ ()) / (1 - G.discount) := by
    intro ρ i
    have hfix := congrFun ((G.playerMDP i).policyValue_fixed
      (OptimizationDynamics.FiniteMarkovGame.jointPolicy ρ)) ()
    have hstep : G.playerValue ρ i () =
        expectedLoss (fun j ↦ G.cost j ()) i
          (OptimizationDynamics.FiniteMarkovGame.mixedAt ρ ()) +
          (G.discount : ℝ) * G.playerValue ρ i () := by
      have hfix' := hfix.symm
      dsimp only [FiniteMDP.policyOperator, FiniteMDP.actionValue,
        OptimizationDynamics.FiniteMarkovGame.playerValue,
        OptimizationDynamics.FiniteMarkovGame.playerMDP,
        OptimizationDynamics.FiniteMarkovGame.jointPolicy,
        FiniteProbability.expectation, expectedLoss, productDistribution] at hfix' ⊢
      have htrans_one : ∀ a : (j : I) → A j, G.transition () a default = 1 := fun a ↦ by
        have hs := (G.transition_mem () a).2
        simpa only [Fintype.sum_unique] using hs
      have hsum_one : ∑ a : (j : I) → A j,
          (∏ j : I, OptimizationDynamics.FiniteMarkovGame.mixedAt ρ () j (a j)) = 1 :=
        (OptimizationDynamics.FiniteMarkovGame.jointPolicy ρ ()).2.2
      conv_lhs => rw [hfix']
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      calc ∑ x : (j : I) → A j,
              (∏ j : I, OptimizationDynamics.FiniteMarkovGame.mixedAt ρ () j (x j)) *
                ((G.discount : ℝ) * ∑ s₁ : Unit,
                  G.transition () x s₁ * G.playerValue ρ i s₁)
          = ∑ x : (j : I) → A j,
              (∏ j : I, OptimizationDynamics.FiniteMarkovGame.mixedAt ρ () j (x j)) *
                ((G.discount : ℝ) * G.playerValue ρ i ()) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Fintype.sum_unique, htrans_one x, one_mul]
        _ = (∑ x : (j : I) → A j,
              ∏ j : I, OptimizationDynamics.FiniteMarkovGame.mixedAt ρ () j (x j)) *
              ((G.discount : ℝ) * G.playerValue ρ i ()) := (Finset.sum_mul _ _ _).symm
        _ = (G.discount : ℝ) * G.playerValue ρ i () := by rw [hsum_one, one_mul]
    have h1γ : 0 < 1 - (G.discount : ℝ) := sub_pos.mpr (by exact_mod_cast G.discount_lt_one)
    rw [eq_div_iff h1γ.ne']
    linarith
  have hne : (mixedExtension (fun i ↦ G.cost i ())).IsNashEquilibrium
      (OptimizationDynamics.FiniteMarkovGame.mixedAt π ()) := by
    refine ⟨fun i _ ↦ (π i ()).2, fun i y hy ↦ ?_⟩
    let σ : StationaryPolicy Unit (fun _ ↦ A i) := fun _ ↦ ⟨y, hy⟩
    have hle := hπ i σ ()
    rw [hval π i, hval (deviate π i σ) i,
      OptimizationDynamics.FiniteMarkovGame.mixedAt_deviate π i σ ()] at hle
    have h1γ : 0 < 1 - (G.discount : ℝ) := sub_pos.mpr (by exact_mod_cast G.discount_lt_one)
    have hmul := (div_le_div_iff_of_pos_right h1γ).mp hle
    exact hmul
  exact ⟨π, hπ, hne⟩

end OptimizationDynamics.Unification
