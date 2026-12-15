/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MixedExtension
import OptimizationDynamics.Game.BestResponse
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Algebra.Module.ModuleTopology
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.Existence

/-!
# Mixed Nash existence in every finite game

The expected-loss vectors are polynomial in the mixed strategies, hence continuous. Their
variational inequality has a solution on the nonempty compact convex product of simplices.
The existing Nash–VI equivalence gives an equilibrium, without a supplied best response or
fixed point. No restriction is placed on the finite game's losses.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] (ℓ : ι → (∀ j, A j) → ℝ)

/-- Continuity of each player's expected-loss linear functional. -/
theorem continuous_lossFunctional (i : ι) : Continuous (lossFunctional ℓ i) := by
  unfold lossFunctional
  exact continuous_finsetSum _ fun b _ ↦ (continuous_lossVector ℓ i b).smul continuous_const

omit [∀ i, DecidableEq (A i)] in
/-- The pseudo-gradient of a finite mixed extension is continuous everywhere. -/
theorem continuous_operator_mixedExtension : Continuous (mixedExtension ℓ).operator := by
  classical
  have heq : (mixedExtension ℓ).operator = fun x ↦
      ∑ i, (lossFunctional ℓ i x).comp (ContinuousLinearMap.proj i) := by
    funext x
    simp only [operator, individualGradient_mixedExtension]
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_lossFunctional ℓ i).clm_comp continuous_const

omit [∀ i, DecidableEq (A i)] in
/-- **Nash's existence theorem**: every finite game with a nonempty action set for each player
admits a mixed Nash equilibrium, as in [nash1951]. Players minimize arbitrary real losses. -/
@[main_result, cite nash1951 "Existence Theorem"]
theorem exists_isNashEquilibrium_mixedExtension [∀ i, Nonempty (A i)] :
    ∃ x, (mixedExtension ℓ).IsNashEquilibrium x := by
  classical
  have hconv : Convex ℝ (mixedExtension ℓ).profiles :=
    convex_pi fun _ _ ↦ convex_simplex
  have hcomp : IsCompact (mixedExtension ℓ).profiles :=
    isCompact_univ_pi fun _ ↦ isCompact_simplex
  have hne : (mixedExtension ℓ).profiles.Nonempty :=
    ⟨fun i ↦ simplexBarycenter (A i), fun _ _ ↦ simplexBarycenter_mem_simplex⟩
  obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_continuousOn hconv hcomp hne
    (continuous_operator_mixedExtension ℓ).continuousOn
  exact ⟨x, isNashEquilibrium_mixedExtension_iff_isVISolution.mpr hx⟩

end OptimizationDynamics.Game
