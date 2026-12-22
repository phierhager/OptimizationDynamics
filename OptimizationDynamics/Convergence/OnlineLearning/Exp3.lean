/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Exp3
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import OptimizationDynamics.Foundations.Analysis.SpecialFunctions.ExpQuadratic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Expected regret of EXP3

The log partition inequality is applied after each sampled arm. Averaging the
importance-weighted linear term recovers the comparator's loss, and the expected
quadratic term is the sum of the squared true losses.
-/

public section

open Finset

namespace OptimizationDynamics

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {η : ℝ} {ℓ : List I → I → ℝ}

omit [Nonempty I] in
private theorem importanceWeighted_pairings {p r : I → ℝ} {j : I} (hp : p j ≠ 0) :
    (∑ i, p i * importanceWeightedEstimate p r i j) = r j ∧
      (∑ i, p i * importanceWeightedEstimate p r i j ^ 2) = r j ^ 2 / p j := by
  constructor
  · rw [sum_eq_single j]
    · rw [importanceWeightedEstimate_self, mul_div_cancel₀ _ hp]
    · intro i _ hi
      rw [importanceWeightedEstimate_of_ne _ _ hi.symm, mul_zero]
    · simp
  · rw [sum_eq_single j]
    · rw [importanceWeightedEstimate_self]
      field_simp
    · intro i _ hi
      rw [importanceWeightedEstimate_of_ne _ _ hi.symm, zero_pow two_ne_zero, mul_zero]
    · simp

omit [Nonempty I] in
private noncomputable def surplus (η : ℝ) (ℓ : List I → I → ℝ) (i : I) (h : List I) : ℝ :=
  Real.log (∑ b, exp3Weight η ℓ h b) - Real.log (exp3Weight η ℓ h i)

omit [Nonempty I] in
private theorem surplus_nonneg (i : I) (h : List I) : 0 ≤ surplus η ℓ i h := by
  apply sub_nonneg.mpr (Real.log_le_log (exp3Weight_pos η ℓ h i) ?_)
  exact single_le_sum (fun j _ ↦ (exp3Weight_pos η ℓ h j).le) (mem_univ i)

private theorem log_partition_cons_le (hη : 0 < η) (hℓ : ∀ h j, ℓ h j ∈ Set.Icc (0 : ℝ) 1)
    (h : List I) (j : I) :
    Real.log (∑ b, exp3Weight η ℓ (j :: h) b) - Real.log (∑ b, exp3Weight η ℓ h b) ≤
      -η * ℓ h j + η ^ 2 / 2 * (ℓ h j ^ 2 / exp3Policy η ℓ h j) := by
  let p := exp3Policy η ℓ h
  let z := fun i ↦ importanceWeightedEstimate p (ℓ h) i j
  let Z := fun a ↦ ∑ i, exp3Weight η ℓ a i
  have hp := exp3Policy_mem_positiveSimplex η ℓ h
  have hz (i : I) : 0 ≤ z i := by
    by_cases hji : j = i
    · subst i
      rw [show z j = ℓ h j / p j from importanceWeightedEstimate_self _ _ _]
      exact div_nonneg (hℓ h j).1 (hp.1 j).le
    · rw [show z i = 0 from importanceWeightedEstimate_of_ne _ _ hji]
  have hr : Z (j :: h) / Z h = ∑ i, p i * Real.exp (-η * z i) := by
    simp only [Z, exp3Weight_cons, sum_div, p, z, exp3Policy_apply, mul_div_right_comm]
  have hlog := Real.log_le_sub_one_of_pos
    (div_pos (sum_exp3Weight_pos η ℓ (j :: h)) (sum_exp3Weight_pos η ℓ h))
  change Real.log (Z (j :: h) / Z h) ≤ Z (j :: h) / Z h - 1 at hlog
  rw [Real.log_div (sum_exp3Weight_pos η ℓ (j :: h)).ne' (sum_exp3Weight_pos η ℓ h).ne', hr] at hlog
  obtain ⟨hfirst, hsecond⟩ := importanceWeighted_pairings (r := ℓ h) (hp.1 j).ne'
  have hquad : ∑ i, p i * Real.exp (-η * z i) ≤
      1 - η * ℓ h j + η ^ 2 / 2 * (ℓ h j ^ 2 / p j) := by
    calc
      _ ≤ ∑ i, p i * (1 - η * z i + (η * z i) ^ 2 / 2) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [neg_mul] using exp_neg_le_quadratic (mul_nonneg hη.le (hz i))) (hp.1 i).le
      _ = (∑ i, p i) - η * (∑ i, p i * z i) + η ^ 2 / 2 * (∑ i, p i * z i ^ 2) := by
        have heq (i : I) : p i * (1 - η * z i + (η * z i) ^ 2 / 2) =
            p i - η * (p i * z i) + η ^ 2 / 2 * (p i * z i ^ 2) := by ring
        simp only [heq, sum_add_distrib, sum_sub_distrib, mul_sum]
      _ = _ := by rw [hp.2, hfirst, hsecond]
  change Real.log (Z (j :: h)) - Real.log (Z h) ≤ _
  linarith

private theorem exp3_surplus_progress (hη : 0 < η) (hℓ : ∀ h j, ℓ h j ∈ Set.Icc (0 : ℝ) 1)
    (h : List I) (i : I) :
    (∑ j, exp3Policy η ℓ h j * (surplus η ℓ i (j :: h) + η * (ℓ h j - ℓ h i))) ≤
      surplus η ℓ i h + (η ^ 2 / 2) * Fintype.card I := by
  let p := exp3Policy η ℓ h
  have hp := exp3Policy_mem_positiveSimplex η ℓ h
  have hmass : ∑ j, p j = 1 := hp.2
  have hstep (j : I) : surplus η ℓ i (j :: h) + η * (ℓ h j - ℓ h i) ≤
      surplus η ℓ i h + η * (importanceWeightedEstimate p (ℓ h) i j - ℓ h i) +
        (η ^ 2 / 2) * (ℓ h j ^ 2 / p j) := by
    have hb := log_partition_cons_le hη hℓ h j
    simp only [surplus]
    rw [exp3Weight_cons, Real.log_mul (exp3Weight_pos η ℓ h i).ne' (Real.exp_ne_zero _),
      Real.log_exp]
    dsimp [p]
    linarith
  change (∑ j, p j * _) ≤ _
  refine (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hstep j)
    (show 0 ≤ p j from (hp.1 j).le)).trans ?_
  have hmean := sum_mul_importanceWeightedEstimate (p := p) (ℓ h) (hp.1 i).ne'
  have hsecond (j : I) : p j * (η ^ 2 / 2 * (ℓ h j ^ 2 / p j)) = η ^ 2 / 2 * ℓ h j ^ 2 := by
    have hne : p j ≠ 0 := (hp.1 j).ne'
    field_simp [hne]
  have hloss (j : I) : ℓ h j ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (hℓ h j).1 (hℓ h j).2 2).trans_eq (one_pow _)
  simp only [mul_add, sum_add_distrib, hsecond, ← sum_mul (f := p)]
  have hlin : (∑ j, p j * (η * (importanceWeightedEstimate p (ℓ h) i j - ℓ h i))) = 0 := by
    calc
      _ = η * ((∑ j, p j * importanceWeightedEstimate p (ℓ h) i j) - (∑ j, p j) * ℓ h i) := by
        simp only [mul_sub, sum_sub_distrib, sum_mul, mul_sum]
        congr 1 <;> exact sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hmean, hp.2, one_mul, sub_self, mul_zero]
  rw [hlin, hmass, one_mul, add_zero]
  refine add_le_add_right ?_ _
  calc
    _ ≤ ∑ _j : I, η ^ 2 / 2 := sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (by positivity) (hloss j)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- Expected regret of EXP3 against any fixed arm. The losses may depend on the past history
    before the current arm is drawn. This is the loss-based analysis of [bubeck2012], Theorem 3.1,
    stated for all positive learning rates and an explicit finite-tree distribution. -/
@[main_result, cite bubeck2012 "Theorem 3.1, EXP3 expected regret" (relation := generalizes),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "log(number of arms) / η + η T |I| / 2 in expectation")]
theorem exp3_expected_regret_le (hη : 0 < η) (hℓ : ∀ h j, ℓ h j ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (i : I) : exp3ExpectedRegretFrom η ℓ i T [] ≤
      Real.log (Fintype.card I) / η + η * T * Fintype.card I / 2 := by
  let c := η ^ 2 / 2 * Fintype.card I
  have hb (n : ℕ) (h : List I) :
      η * exp3ExpectedRegretFrom η ℓ i n h ≤ surplus η ℓ i h + c * n := by
    induction n generalizing h with
    | zero =>
      rw [exp3ExpectedRegretFrom_zero, Nat.cast_zero, mul_zero, mul_zero, add_zero]
      exact surplus_nonneg i h
    | succ n ih =>
      let p := exp3Policy η ℓ h
      have hp := exp3Policy_mem_positiveSimplex η ℓ h
      have hmass : ∑ j, p j = 1 := hp.2
      change η * (∑ j, p j * (ℓ h j - ℓ h i +
        exp3ExpectedRegretFrom η ℓ i n (j :: h))) ≤ _
      rw [mul_sum]
      calc
        _ ≤ ∑ j, p j * (surplus η ℓ i (j :: h) + η * (ℓ h j - ℓ h i) + c * n) := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (by nlinarith only [ih (j :: h)]) (hp.1 j).le
        _ = (∑ j, p j * (surplus η ℓ i (j :: h) + η * (ℓ h j - ℓ h i))) + c * n := by
          simp only [mul_add, sum_add_distrib, ← sum_mul (f := p), hmass, one_mul]
        _ ≤ _ := by
          have h := exp3_surplus_progress hη hℓ h i
          push_cast
          dsimp [c]
          linarith
  have hinit : surplus η ℓ i [] = Real.log (Fintype.card I) := by
    simp only [surplus, exp3Weight_nil, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Real.log_one, sub_zero]
  have h := hb T []
  rw [hinit] at h
  apply (mul_le_mul_iff_right₀ hη).mp
  calc
    _ ≤ Real.log (Fintype.card I) + c * T := by simpa only [mul_comm η] using h
    _ = _ := by dsimp [c]; field_simp

@[deprecated (since := "2026-12-13")]
alias exp3ExpectedRegret_le := OptimizationDynamics.exp3_expected_regret_le

end OptimizationDynamics
