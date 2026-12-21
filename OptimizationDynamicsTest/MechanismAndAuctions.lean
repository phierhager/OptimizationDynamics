/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MechanismAndAuction

/-!
# Regression tests for mechanism design and auction theory (`10.24`, `10.25`)
-/

open Set MeasureTheory OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.MechanismAndAuctions

/-- Two-bidder highest-bid winner selector with tie-breaking in favor of bidder `false`. -/
noncomputable def twoBidderWinner (b : Bool → ℝ) : Bool :=
  if b true ≤ b false then false else true

private lemma twoBidderWinner_max (b : Bool → ℝ) (j : Bool) : b j ≤ b (twoBidderWinner b) := by
  dsimp only [twoBidderWinner]
  split_ifs with h
  · cases j <;> simp [h]
  · cases j <;> linarith [not_le.mp h]

example :
    (∀ (i : Bool) (vi : ℝ) (b : Bool → ℝ) (bi' : ℝ),
      vickreyUtil twoBidderWinner i vi (Function.update b i bi') ≤
        vickreyUtil twoBidderWinner i vi (Function.update b i vi)) ∧
    (∀ (v : Bool → ℝ) (j : Bool), v j ≤ v (twoBidderWinner v)) ∧
    (∀ (b : Bool → ℝ), (∀ j, 0 ≤ b j) → ∀ i, 0 ≤ vickreyPay twoBidderWinner b i) ∧
    (∀ (i : Bool) (vi : ℝ), 0 ≤ vi → ∀ (b : Bool → ℝ),
      0 ≤ vickreyUtil twoBidderWinner i vi (Function.update b i vi)) :=
  vickrey_dsic_efficient_ir twoBidderWinner twoBidderWinner_max

example :
    let x : ℝ → ℝ := fun v ↦ v
    let pFP : ℝ → ℝ := fun v ↦ v * (v / 2)
    let pSP : ℝ → ℝ := fun v ↦ ∫ t in (0 : ℝ)..v, t
    IsSingleParamIC x pFP 0 1 ∧
      IsSingleParamIC x pSP 0 1 ∧
      (2 * ∫ v in (0 : ℝ)..1, pFP v = 1 / 3) ∧
      (2 * ∫ v in (0 : ℝ)..1, pSP v = 1 / 3) :=
  uniform_twoBidder_first_eq_second_revenue

example {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
    {M : ι → Type*} {O : Type*} (mech : Mechanism ι M O) (u : ∀ i, Θ i → O → ℝ)
    (s : ∀ i, Θ i → M i) (hs : IsDominantStrategyEquilibrium mech u s) :
    IsDSIC ⟨fun θ ↦ mech.outcome (fun j ↦ s j (θ j))⟩ u :=
  (revelationPrinciple_dsic mech u hs).1

example {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} {A : Type*}
    [Fintype A] [Nonempty A] (val : ∀ i, Θ i → A → ℝ) (alloc : (∀ i, Θ i) → A)
    (heff : ∀ (θ : ∀ j, Θ j) (a : A), ∑ j, val j (θ j) a ≤ ∑ j, val j (θ j) (alloc θ))
    {i : ι} {θ : ∀ j, Θ j} (hnn : ∀ a : A, 0 ≤ val i (θ i) a) :
    0 ≤ clarkePay val alloc i θ ∧ 0 ≤ val i (θ i) (alloc θ) - clarkePay val alloc i θ :=
  ⟨clarke_noPositiveTransfers val alloc i θ,
    clarke_individuallyRational val alloc heff hnn⟩

end OptimizationDynamicsTest.MechanismAndAuctions
