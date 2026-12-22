/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Supermodular

/-!
# Regression tests for supermodular games and comparative statics (`10.17`–`10.18`)
-/

open Set OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.SupermodularGames

/-- Two-player coordination game on `Bool` (`false < true`) with strategic complements:
`(false, false)` and `(true, true)` are both pure Nash equilibria, with
`(false, false) < (true, true)`. -/
def coordGame (θ : Bool) : Game Bool (fun _ ↦ Bool) where
  strategies _ := Set.univ
  loss _ x :=
    if x false = x true then (if x false then (if θ then 0 else 2) else 1) else 4

lemma coordGame_increasingDifferences (θ : Bool) :
    (coordGame θ).HasIncreasingDifferences := by
  change ∀ x x' : Bool → Bool, x ∈ (coordGame θ).profiles → x' ∈ (coordGame θ).profiles →
    (∀ j, x j ≤ x' j) → ∀ i : Bool, ∀ a b : Bool, a ∈ (coordGame θ).strategies i →
    b ∈ (coordGame θ).strategies i → a ≤ b →
    (coordGame θ).loss i (Game.deviate x' i b) - (coordGame θ).loss i (Game.deviate x' i a) ≤
      (coordGame θ).loss i (Game.deviate x i b) - (coordGame θ).loss i (Game.deviate x i a)
  intro x x' _ _ hxx' i a b _ _ hab
  cases i <;> cases a <;> cases b <;>
    (try exact le_of_eq (by simp)) <;> (try exact absurd hab (by decide))
  · cases hx : x true <;> cases hx' : x' true <;> cases θ <;>
      (have htrue : x true ≤ x' true := hxx' true
       rw [hx, hx'] at htrue
       first
       | exact absurd htrue (by decide)
       | (simp only [coordGame, Game.deviate, Function.update, hx, hx',
            Bool.false_eq_true, ↓reduceIte]
          norm_num))
  · cases hx : x false <;> cases hx' : x' false <;> cases θ <;>
      (have hfalse : x false ≤ x' false := hxx' false
       rw [hx, hx'] at hfalse
       first
       | exact absurd hfalse (by decide)
       | (simp only [coordGame, Game.deviate, Function.update, hx, hx',
            Bool.false_eq_true, ↓reduceIte]
          norm_num))

example : ∃ xMin xMax : Bool → Bool,
    (coordGame true).IsNashEquilibrium xMin ∧ (coordGame true).IsNashEquilibrium xMax ∧
    xMin ≤ xMax ∧ ∀ x, (coordGame true).IsNashEquilibrium x → xMin ≤ x ∧ x ≤ xMax :=
  exists_least_greatest_isNashEquilibrium_of_finite_linearOrder
    (coordGame true) (fun _ ↦ rfl) (coordGame_increasingDifferences true)

/-- Monotone comparative statics (`θ = false ≤ true` decreases the cost of playing `true`). -/
example {θ₁ θ₂ : Bool} (hθ : θ₁ ≤ θ₂) :
    ∃ xMin xMax : Bool → (Bool → Bool),
      (∀ θ, (coordGame θ).IsNashEquilibrium (xMin θ) ∧
        (coordGame θ).IsNashEquilibrium (xMax θ)) ∧
      xMin θ₁ ≤ xMin θ₂ ∧ xMax θ₁ ≤ xMax θ₂ := by
  have hbr_inf : ∀ θ (x : Bool → Bool) i,
      sInf ((coordGame θ).bestResponseSet i x) ∈ (coordGame θ).bestResponseSet i x := by
    intro θ x i
    by_cases hle : (coordGame θ).loss i (Game.deviate x i false) ≤
        (coordGame θ).loss i (Game.deviate x i true)
    · have h0 : false ∈ (coordGame θ).bestResponseSet i x := by
        refine ⟨Set.mem_univ _, fun b _ ↦ ?_⟩
        change (coordGame θ).loss i (Game.deviate x i false) ≤
          (coordGame θ).loss i (Game.deviate x i b)
        cases b <;> [exact le_rfl; exact hle]
      have hsInf : sInf ((coordGame θ).bestResponseSet i x) = false :=
        le_antisymm (sInf_le h0) bot_le
      rwa [hsInf]
    · have h1 : true ∈ (coordGame θ).bestResponseSet i x := by
        refine ⟨Set.mem_univ _, fun b _ ↦ ?_⟩
        change (coordGame θ).loss i (Game.deviate x i true) ≤
          (coordGame θ).loss i (Game.deviate x i b)
        cases b <;> [exact (not_le.mp hle).le; exact le_rfl]
      have hnot0 : false ∉ (coordGame θ).bestResponseSet i x := fun hf ↦
        hle (hf.2 (Set.mem_univ true))
      have hsInf : sInf ((coordGame θ).bestResponseSet i x) = true :=
        le_antisymm (sInf_le h1) (le_sInf fun b hb ↦ by
          cases b <;> [exact absurd hb hnot0; exact le_rfl])
      rwa [hsInf]
  have hbr_sup : ∀ θ (x : Bool → Bool) i,
      sSup ((coordGame θ).bestResponseSet i x) ∈ (coordGame θ).bestResponseSet i x := by
    intro θ x i
    by_cases hle : (coordGame θ).loss i (Game.deviate x i true) ≤
        (coordGame θ).loss i (Game.deviate x i false)
    · have h1 : true ∈ (coordGame θ).bestResponseSet i x := by
        refine ⟨Set.mem_univ _, fun b _ ↦ ?_⟩
        change (coordGame θ).loss i (Game.deviate x i true) ≤
          (coordGame θ).loss i (Game.deviate x i b)
        cases b <;> [exact hle; exact le_rfl]
      have hsSup : sSup ((coordGame θ).bestResponseSet i x) = true :=
        le_antisymm le_top (le_sSup h1)
      rwa [hsSup]
    · have h0 : false ∈ (coordGame θ).bestResponseSet i x := by
        refine ⟨Set.mem_univ _, fun b _ ↦ ?_⟩
        change (coordGame θ).loss i (Game.deviate x i false) ≤
          (coordGame θ).loss i (Game.deviate x i b)
        cases b <;> [exact le_rfl; exact (not_le.mp hle).le]
      have hnot1 : true ∉ (coordGame θ).bestResponseSet i x := fun ht ↦
        hle (ht.2 (Set.mem_univ false))
      have hsSup : sSup ((coordGame θ).bestResponseSet i x) = false :=
        le_antisymm (sSup_le fun b hb ↦ by
          cases b <;> [exact le_rfl; exact absurd hb hnot1]) (le_sSup h0)
      rwa [hsSup]
  have hcross : ∀ ⦃θ₁ θ₂ : Bool⦄, θ₁ ≤ θ₂ → ∀ ⦃x : Bool → Bool⦄, ∀ i, ∀ ⦃a b : Bool⦄,
      a ≤ b →
      (coordGame θ₂).loss i (Game.deviate x i b) -
          (coordGame θ₂).loss i (Game.deviate x i a) ≤
        (coordGame θ₁).loss i (Game.deviate x i b) -
          (coordGame θ₁).loss i (Game.deviate x i a) := by
    intro θ₁ θ₂ hθ x i a b hab
    cases θ₁ <;> cases θ₂ <;> cases i <;> cases a <;> cases b <;>
      (try exact le_of_eq (by simp)) <;>
      (try exact absurd hθ (by decide)) <;>
      (try exact absurd hab (by decide)) <;>
      (cases hx : x false <;> cases hy : x true <;>
        simp [coordGame, Game.deviate_same, Game.deviate_of_ne, hx, hy])
  have hcs := comparativeStatics_least_greatest
    coordGame (fun _ _ ↦ rfl) (fun θ ↦ isSubmodularInOwn_of_linearOrder (coordGame θ))
    coordGame_increasingDifferences hcross hbr_inf hbr_sup hθ
  let xMin : Bool → (Bool → Bool) := fun θ ↦ OrderHom.lfp (brInfHom (coordGame θ) (fun _ ↦ rfl)
    (isSubmodularInOwn_of_linearOrder (coordGame θ)) (coordGame_increasingDifferences θ)
    (hbr_inf θ))
  let xMax : Bool → (Bool → Bool) := fun θ ↦ OrderHom.gfp (brSupHom (coordGame θ) (fun _ ↦ rfl)
    (isSubmodularInOwn_of_linearOrder (coordGame θ)) (coordGame_increasingDifferences θ)
    (hbr_sup θ))
  refine ⟨xMin, xMax, fun θ ↦ ⟨?_, ?_⟩, hcs.1, hcs.2⟩
  · refine ⟨(coordGame θ).mem_profiles.mpr fun _ ↦ Set.mem_univ _, fun i y _ ↦ ?_⟩
    have hfix := congrFun (OrderHom.isFixedPt_lfp (brInfHom (coordGame θ) (fun _ ↦ rfl)
      (isSubmodularInOwn_of_linearOrder (coordGame θ)) (coordGame_increasingDifferences θ)
      (hbr_inf θ))) i
    have hmem := hbr_inf θ (xMin θ) i
    change sInf ((coordGame θ).bestResponseSet i (xMin θ)) = xMin θ i at hfix
    rw [hfix] at hmem
    have hle : (coordGame θ).loss i (Game.deviate (xMin θ) i (xMin θ i)) ≤
        (coordGame θ).loss i (Game.deviate (xMin θ) i y) := hmem.2 (Set.mem_univ y)
    rwa [Game.deviate_self] at hle
  · refine ⟨(coordGame θ).mem_profiles.mpr fun _ ↦ Set.mem_univ _, fun i y _ ↦ ?_⟩
    have hfix := congrFun (OrderHom.isFixedPt_gfp (brSupHom (coordGame θ) (fun _ ↦ rfl)
      (isSubmodularInOwn_of_linearOrder (coordGame θ)) (coordGame_increasingDifferences θ)
      (hbr_sup θ))) i
    have hmem := hbr_sup θ (xMax θ) i
    change sSup ((coordGame θ).bestResponseSet i (xMax θ)) = xMax θ i at hfix
    rw [hfix] at hmem
    have hle : (coordGame θ).loss i (Game.deviate (xMax θ) i (xMax θ i)) ≤
        (coordGame θ).loss i (Game.deviate (xMax θ) i y) := hmem.2 (Set.mem_univ y)
    rwa [Game.deviate_self] at hle

/-- Two-player strategic substitutes (`loss` has `HasDecreasingDifferences`) become strategic
complements after reversing the second player's order (`DualSecond`). -/
def antiCoordGame : Game Bool (fun _ ↦ Bool) where
  strategies _ := Set.univ
  loss _ x := if x false = x true then 4 else 1

example :
    let G' : Game Bool (DualSecond (fun _ : Bool ↦ Bool)) := {
      strategies := fun _ ↦ Set.univ
      loss := fun b x ↦ antiCoordGame.loss b (fun j ↦ match j with
        | false => x false
        | true => OrderDual.ofDual (x true)) }
    G'.HasIncreasingDifferences := by
  refine twoPlayer_strategicSubstitutes_to_complements antiCoordGame (fun _ ↦ rfl) ?_
  change ∀ x x' : Bool → Bool, x ∈ antiCoordGame.profiles → x' ∈ antiCoordGame.profiles →
    (∀ j, x j ≤ x' j) → ∀ i : Bool, ∀ a b : Bool, a ∈ antiCoordGame.strategies i →
    b ∈ antiCoordGame.strategies i → a ≤ b →
    antiCoordGame.loss i (Game.deviate x i b) - antiCoordGame.loss i (Game.deviate x i a) ≤
      antiCoordGame.loss i (Game.deviate x' i b) - antiCoordGame.loss i (Game.deviate x' i a)
  intro x x' _ _ hxx' i a b _ _ hab
  cases i <;> cases a <;> cases b <;>
    (try exact le_of_eq (by simp)) <;> (try exact absurd hab (by decide))
  · cases hx : x true <;> cases hx' : x' true <;>
      (have htrue : x true ≤ x' true := hxx' true
       rw [hx, hx'] at htrue
       first
       | exact absurd htrue (by decide)
       | (simp only [antiCoordGame, Game.deviate, Function.update, hx, hx', Bool.true_eq_false]
          norm_num))
  · cases hx : x false <;> cases hx' : x' false <;>
      (have hfalse : x false ≤ x' false := hxx' false
       rw [hx, hx'] at hfalse
       first
       | exact absurd hfalse (by decide)
       | (simp only [antiCoordGame, Game.deviate, Function.update, hx, hx', Bool.false_eq_true]
          norm_num))

end OptimizationDynamicsTest.SupermodularGames
