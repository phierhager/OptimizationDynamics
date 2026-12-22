/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Algebra.Module.ModuleTopology
import OptimizationDynamics.Meta.Provenance

/-!
# Network Game Foundations (`21.20`)

This module links multiplayer network games with `OptimizationDynamics.Game` over an arbitrary
real Hilbert space `H`, defining strongly monotone game pseudo-gradients `IsStronglyMonotoneGameOp`
and proving uniqueness of Nash equilibria `networkGame_nash_unique` (`[pavel2020]`, Lemma 1).
-/

@[expose] public section

namespace OptimizationDynamics.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.VI
open scoped InnerProductSpace

section NetworkGameStructure

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A multi-agent game pseudo-gradient `F : V → (V → H) → H` is `μ`-strongly monotone if
`μ * ∑ i, ‖x i - y i‖² ≤ ∑ i, ⟪F i x - F i y, x i - y i⟫` for all strategy profiles `x y`. -/
def IsStronglyMonotoneGameOp (F : V → (V → H) → H) (μ : ℝ) : Prop :=
  ∀ x y : V → H, μ * ∑ i : V, ‖x i - y i‖ ^ 2 ≤ ∑ i : V, ⟪F i x - F i y, x i - y i⟫_ℝ

omit [Fintype V] in
/-- In an unconstrained smooth game `G : Game V (fun _ ↦ H)` whose player losses are convex in the
player's own strategy and have Hilbert gradient `F i x`, a profile `xStar` is a Nash equilibrium if
and only if `∀ i, F i xStar = 0`. -/
private lemma networkGame_isNashEquilibrium_iff_pseudoGrad_zero
    (G : Game V (fun _ : V ↦ H)) (F : V → (V → H) → H)
    (huniv : ∀ i, G.strategies i = Set.univ)
    (hconv : ∀ x i, ConvexOn ℝ Set.univ (fun y ↦ G.loss i (Game.deviate x i y)))
    (hdiff : ∀ i x, HasFDerivAt (fun y ↦ G.loss i (Game.deviate x i y)) (innerSL ℝ (F i x)) (x i))
    (xStar : V → H) :
    G.IsNashEquilibrium xStar ↔ ∀ i, F i xStar = 0 := by
  have hmem : xStar ∈ G.profiles := by rw [Game.mem_profiles]; intro j; rw [huniv j]; trivial
  constructor
  · intro hne i
    have hmin : IsLocalMin (fun y ↦ G.loss i (Game.deviate xStar i y)) (xStar i) := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hle := hne.2 i y (by rw [huniv i]; trivial)
      simpa only [Game.deviate_self] using hle
    have h0 : innerSL ℝ (F i xStar) = 0 :=
      IsLocalMin.hasFDerivAt_eq_zero hmin (hdiff i xStar)
    have hin : ⟪F i xStar, F i xStar⟫_ℝ = 0 := by
      have h := congrArg (fun φ : H →L[ℝ] ℝ ↦ φ (F i xStar)) h0
      simpa only [innerSL_apply_apply, zero_apply] using h
    exact inner_self_eq_zero.mp hin
  · intro hzero
    refine ⟨hmem, fun i y _ ↦ ?_⟩
    have htan := (hconv xStar i).fderiv_apply_sub_le (Set.mem_univ (xStar i)) (Set.mem_univ y)
      (hdiff i xStar)
    simp only [Game.deviate_self, innerSL_apply_apply, hzero i, inner_zero_left] at htan
    linarith

/-- **Uniqueness of Nash equilibrium (`[pavel2020]`, Lemma 1)** in a monotone game over an
arbitrary real Hilbert space `H` with arbitrary convex strategy sets `G.strategies i`: if the game's
pseudo-gradient `F` is `μ`-strongly monotone (`μ > 0`), then `G` admits at most one Nash
equilibrium.
This theorem differs from `[pavel2020]` Lemma 1 by establishing uniqueness via the variational
inequality characterization on an arbitrary real Hilbert space `H` and general convex sets. -/
@[main_result, cite pavel2020 "Lemma 1, Uniqueness of Nash equilibrium under strong monotonicity"
    (relation := adapted)]
theorem networkGame_nash_unique
    (G : Game V (fun _ : V ↦ H)) (F : V → (V → H) → H) {μ : ℝ} (hμ : 0 < μ)
    (hmono : IsStronglyMonotoneGameOp F μ)
    (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hdiff : ∀ i x, HasFDerivAt (fun y ↦ G.loss i (Game.deviate x i y)) (innerSL ℝ (F i x)) (x i))
    {x₁ x₂ : V → H} (hx₁ : G.IsNashEquilibrium x₁) (hx₂ : G.IsNashEquilibrium x₂) :
    x₁ = x₂ := by
  have hvi₁ := hx₁.isVISolution hconv fun i ↦ (hdiff i x₁).differentiableAt
  have hvi₂ := hx₂.isVISolution hconv fun i ↦ (hdiff i x₂).differentiableAt
  have h12 := hvi₁.2 hvi₂.1
  have h21 := hvi₂.2 hvi₁.1
  rw [G.operator_apply] at h12 h21
  have hgrad1 : ∀ i, G.individualGradient i x₁ = innerSL ℝ (F i x₁) :=
    fun i ↦ (hdiff i x₁).fderiv
  have hgrad2 : ∀ i, G.individualGradient i x₂ = innerSL ℝ (F i x₂) :=
    fun i ↦ (hdiff i x₂).fderiv
  have hs1 : 0 ≤ ∑ i : V, ⟪F i x₁, x₂ i - x₁ i⟫_ℝ := by
    simpa only [hgrad1, innerSL_apply_apply, Pi.sub_apply] using h12
  have hs2 : 0 ≤ ∑ i : V, ⟪F i x₂, x₁ i - x₂ i⟫_ℝ := by
    simpa only [hgrad2, innerSL_apply_apply, Pi.sub_apply] using h21
  have hs_opp : ∑ i : V, ⟪F i x₁ - F i x₂, x₁ i - x₂ i⟫_ℝ ≤ 0 := by
    have hrewrite : ∑ i : V, ⟪F i x₁ - F i x₂, x₁ i - x₂ i⟫_ℝ =
        -(∑ i : V, ⟪F i x₁, x₂ i - x₁ i⟫_ℝ) - ∑ i : V, ⟪F i x₂, x₁ i - x₂ i⟫_ℝ := by
      have hterm : ∀ i : V, ⟪F i x₁ - F i x₂, x₁ i - x₂ i⟫_ℝ =
          -⟪F i x₁, x₂ i - x₁ i⟫_ℝ - ⟪F i x₂, x₁ i - x₂ i⟫_ℝ := fun i ↦ by
        rw [inner_sub_left, show x₂ i - x₁ i = -(x₁ i - x₂ i) from by abel,
          inner_neg_right]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith
  have hm := hmono x₁ x₂
  have hsum_le : ∑ i : V, ‖x₁ i - x₂ i‖ ^ 2 ≤ 0 := by nlinarith
  have hterm0 : ∀ i : V, ‖x₁ i - x₂ i‖ ^ 2 = 0 := fun i ↦ by
    have hsingle : ‖x₁ i - x₂ i‖ ^ 2 ≤ ∑ j : V, ‖x₁ j - x₂ j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x₁ j - x₂ j‖) (Finset.mem_univ i)
    exact le_antisymm (hsingle.trans hsum_le) (sq_nonneg _)
  ext i
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hterm0 i)))

end NetworkGameStructure

end

end OptimizationDynamics.Distributed
