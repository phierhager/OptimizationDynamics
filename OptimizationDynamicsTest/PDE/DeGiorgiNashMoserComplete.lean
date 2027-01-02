/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import OptimizationDynamics.Meta.Provenance

/-! # Tests for complete De Giorgi–Nash–Moser Harnack, `C^{0,α}` regularity, and Liouville -/

open MeasureTheory Set Matrix
open scoped ENNReal Matrix
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
open OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete

-- 1. `d = 3` discontinuous elliptic matrix `A(x) = (if x 0 < 0 then 1 else 4) • I_3`
--    on a shifted scaled ball `euclBall x₀ 10`: local zero-`hbmo` Harnack!
example (x₀ : Fin 3 → ℝ) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsol : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ euclBall x₀ (4 * 10) →
      ∫ x, dotProduct
        (((if x 0 < 0 then (1 : ℝ) else 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ gradVec u x)
        (gradVec φ x) = 0) :
    ∀ x ∈ euclBall x₀ 10, ∀ y ∈ euclBall x₀ 10,
      u x ≤ moserLocalHarnackConst 3 1 4 * u y := by
  let A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ (if x 0 < 0 then (1 : ℝ) else 4) • 1
  have hmeas : ∀ i j : Fin 3, Measurable (fun x : Fin 3 → ℝ ↦ A x i j) := fun i j ↦ by
    dsimp [A]
    have hs : MeasurableSet {x : Fin 3 → ℝ | x 0 < 0} :=
      (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
    exact (Measurable.ite hs measurable_const measurable_const).mul measurable_const
  have hell : ∀ x ξ, (1 : ℝ) * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ := fun x ξ ↦ by
    dsimp [A, euclNormSq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul, one_mul]
    have hnn : 0 ≤ dotProduct ξ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hdot : dotProduct ξ ξ = ∑ i : Fin 3, ξ i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    rw [hdot] at hnn ⊢
    split_ifs <;> linarith
  have hbd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ (4 : ℝ) ^ 2 * euclNormSq ξ := fun x ξ ↦ by
    dsimp [A, euclNormSq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    have hnn : 0 ≤ ∑ i : Fin 3, ξ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    split_ifs <;> nlinarith
  exact moser_local_harnack_ball_c1 (d := 3) (by decide) x₀ (A := A) (lam := 1) (Lam := 4)
    (R := 10) zero_lt_one (by norm_num) (by norm_num) hmeas
    (fun x _ ξ ↦ hell x ξ) (fun x _ ξ ↦ hbd x ξ) hu (fun x _ ↦ (hu_pos x).le) hsol

-- 2. Moser (1961) Liouville theorem on the same discontinuous elliptic matrix `A`:
--    any bounded-below entire weak solution is constant!
example {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hbdd : BddBelow (Set.range u))
    (hsol : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, dotProduct
        (((if x 0 < 0 then (1 : ℝ) else 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ gradVec u x)
        (gradVec φ x) = 0) :
    ∀ x y : Fin 3 → ℝ, u x = u y := by
  let A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ (if x 0 < 0 then (1 : ℝ) else 4) • 1
  have hmeas : ∀ i j : Fin 3, Measurable (fun x : Fin 3 → ℝ ↦ A x i j) := fun i j ↦ by
    dsimp [A]
    have hs : MeasurableSet {x : Fin 3 → ℝ | x 0 < 0} :=
      (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
    exact (Measurable.ite hs measurable_const measurable_const).mul measurable_const
  have hell : ∀ x ξ, (1 : ℝ) * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ := fun x ξ ↦ by
    dsimp [A, euclNormSq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul, one_mul]
    have hnn : 0 ≤ dotProduct ξ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hdot : dotProduct ξ ξ = ∑ i : Fin 3, ξ i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    rw [hdot] at hnn ⊢
    split_ifs <;> linarith
  have hbd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ (4 : ℝ) ^ 2 * euclNormSq ξ := fun x ξ ↦ by
    dsimp [A, euclNormSq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    have hnn : 0 ≤ ∑ i : Fin 3, ξ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    split_ifs <;> nlinarith
  obtain ⟨m, hm⟩ := hbdd
  exact moser_liouville_bddBelow_c1 (d := 3) (by decide) (A := A) (lam := 1) (Lam := 4) (m := m)
    zero_lt_one (by norm_num) hmeas hell hbd hu (fun x ↦ hm ⟨x, rfl⟩) hsol

-- 3. Counterexample showing one-sided boundedness is necessary for Liouville:
--    the harmonic polynomial `u(x) = x₀² - x₁²` satisfies `Δu = 2 - 2 = 0` everywhere, is
--    neither bounded below nor bounded above, and is nonconstant!
example :
    let u : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 - x 1 ^ 2
    (∀ x : Fin 3 → ℝ,
      deriv (fun t ↦ deriv (fun s ↦ u (Function.update x 0 s)) t) (x 0) +
      deriv (fun t ↦ deriv (fun s ↦ u (Function.update x 1 s)) t) (x 1) +
      deriv (fun t ↦ deriv (fun s ↦ u (Function.update x 2 s)) t) (x 2) = 0) ∧
    ¬ BddBelow (Set.range u) ∧ ¬ BddAbove (Set.range u) ∧
    u (Pi.single 0 1) ≠ u 0 := by
  intro u
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_⟩
  · have h0 : ∀ t : ℝ, deriv (fun s ↦ u (Function.update x 0 s)) t = 2 * t := fun t ↦ by
      have heq : (fun s ↦ u (Function.update x 0 s)) = fun s ↦ s ^ 2 - x 1 ^ 2 :=
        funext fun s ↦ by simp [u]
      rw [heq]
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 - x 1 ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).sub_const (x 1 ^ 2)
      exact hd.deriv
    have h1 : ∀ t : ℝ, deriv (fun s ↦ u (Function.update x 1 s)) t = -(2 * t) := fun t ↦ by
      have heq : (fun s ↦ u (Function.update x 1 s)) = fun s ↦ x 0 ^ 2 - s ^ 2 :=
        funext fun s ↦ by simp [u]
      rw [heq]
      have hd : HasDerivAt (fun s : ℝ ↦ x 0 ^ 2 - s ^ 2) (-(2 * t)) t := by
        simpa [sub_eq_add_neg] using
          ((hasDerivAt_pow 2 t).const_mul (-1 : ℝ)).const_add (x 0 ^ 2)
      exact hd.deriv
    have h2 : ∀ t : ℝ, deriv (fun s ↦ u (Function.update x 2 s)) t = 0 := fun t ↦ by
      have heq : (fun s ↦ u (Function.update x 2 s)) = fun _ ↦ x 0 ^ 2 - x 1 ^ 2 :=
        funext fun s ↦ by simp [u]
      rw [heq]; exact (hasDerivAt_const t (x 0 ^ 2 - x 1 ^ 2)).deriv
    simp_rw [h0, h1, h2]
    have d0 : deriv (fun t : ℝ ↦ 2 * t) (x 0) = 2 := by
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (x 0) := by
        simpa using (hasDerivAt_id (x 0)).const_mul 2
      exact hd.deriv
    have d1 : deriv (fun t : ℝ ↦ -(2 * t)) (x 1) = -2 := by
      have hd : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * t) (-2) (x 1) := by
        simpa using (hasDerivAt_id (x 1)).const_mul (-2)
      have heq : (fun t : ℝ ↦ -(2 * t)) = fun t : ℝ ↦ (-2 : ℝ) * t := funext fun t ↦ by ring
      rw [heq]; exact hd.deriv
    have d2 : deriv (fun _t : ℝ ↦ (0 : ℝ)) (x 2) = 0 := deriv_const _ _
    linarith
  · rintro ⟨m, hm⟩
    let t : ℝ := max 0 (1 - m)
    have hle := hm ⟨Pi.single 1 t, rfl⟩
    have hval : u (Pi.single 1 t) = -t ^ 2 := by simp [u]
    have ht_ge : 1 - m ≤ t := le_max_right _ _
    have ht_nn : 0 ≤ t := le_max_left _ _
    nlinarith
  · rintro ⟨M, hM⟩
    let t : ℝ := max 0 (M + 1)
    have hle := hM ⟨Pi.single 0 t, rfl⟩
    have hval : u (Pi.single 0 t) = t ^ 2 := by simp [u]
    have ht_ge : M + 1 ≤ t := le_max_right _ _
    have ht_nn : 0 ≤ t := le_max_left _ _
    nlinarith
  · norm_num [u]
