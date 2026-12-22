/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Logit
public import OptimizationDynamics.Game.CorrelatedEquilibrium
import OptimizationDynamics.Game.NashExistence
import OptimizationDynamics.Game.BestResponse
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance

/-!
# Correlated and quantal-response equilibrium existence

Mixed Nash existence gives correlated and coarse correlated equilibria in every finite game.
Brouwer applied to the continuous logit-response map constructs quantal-response equilibria
at every positive temperature. These conclusions require no assumed equilibrium or structural
restriction on the losses.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (ℓ : ι → (∀ j, A j) → ℝ)

/-- Simultaneous logit response is continuous at every temperature. -/
theorem continuous_logitResponse (τ : ℝ) : Continuous (logitResponse ℓ τ) :=
  continuous_pi fun i ↦ continuous_softmax.comp (continuous_pi fun b ↦
    (continuous_lossVector ℓ i b).neg.div_const τ)

/-- At every positive temperature, every finite game has a logit quantal-response equilibrium
as in [mckelvey1995]. No monotonicity or potential structure is assumed. -/
@[main_result, cite mckelvey1995 "Existence of quantal response equilibrium"
  (relation := specializes)]
theorem exists_isLogitQRE {τ : ℝ} (hτ : 0 < τ) : ∃ x, IsLogitQRE ℓ τ x := by
  obtain ⟨x, _, hx⟩ := brouwer_fixedPoint (s := (mixedExtension ℓ).profiles)
    (convex_pi fun _ _ ↦ convex_simplex) (isCompact_univ_pi fun _ ↦ isCompact_simplex)
    ⟨fun i ↦ simplexBarycenter (A i), fun _ _ ↦ simplexBarycenter_mem_simplex⟩
    (f := logitResponse ℓ τ) (fun x _ i _ ↦ softmax_mem_simplex _)
    (continuous_logitResponse ℓ τ).continuousOn
  exact ⟨x, hτ, hx⟩

omit [∀ i, DecidableEq (A i)] in
/-- Every finite game has a correlated equilibrium, as in [aumann1974], by the product law of
a constructed mixed Nash equilibrium. -/
@[main_result, cite aumann1974 "Correlated equilibrium" (relation := specializes)]
theorem exists_isCorrelatedEquilibrium : ∃ μ, IsCorrelatedEquilibrium ℓ μ := by
  obtain ⟨x, hx⟩ := exists_isNashEquilibrium_mixedExtension ℓ
  exact ⟨productDistribution x, hx.isCorrelatedEquilibrium_productDistribution⟩

omit [∀ i, DecidableEq (A i)] in
/-- Every finite game admits a coarse correlated equilibrium. -/
@[main_result, folklore]
theorem exists_isCoarseCorrelatedEquilibrium : ∃ μ, IsCoarseCorrelatedEquilibrium ℓ μ := by
  obtain ⟨μ, hμ⟩ := exists_isCorrelatedEquilibrium ℓ
  exact ⟨μ, hμ.isCoarseCorrelatedEquilibrium⟩
end OptimizationDynamics.Game
