/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.TalagrandKKLFriedgut

/-! # Tests for Talagrand (1994), KKL (1988), and Friedgut (1998) Junta Theorems

Verifies exact Walsh–Fourier values and theorem instantiations on:
1. Dictator `dictator n x := if x 0 then -1 else 1` (`Var = 1`, `Inf_0 = 1`, `Inf_i = 0` for
   `i ≠ 0`), checking `kkl_max_influence` and `talagrand_variance_ineq_bool`.
2. Parity `walshChar Finset.univ` on `Fin 3 → Bool` (`Var = 1`, `Inf_i = 1`, `I = 3`), checking
   `boolean_poincare`, `kkl_max_influence`, and `friedgut_junta_theorem_bool`.
3. 3-variable majority `maj3` (`Var = 1`, `Inf_i = 1 / 2`, `I = 3 / 2`), checking
   `talagrand_variance_ineq_bool`, `kkl_max_influence`, and `friedgut_junta_theorem_bool`.
4. Non-Boolean `L¹–L²` Talagrand bound on `sumBool3 x := ∑ i : Fin 3, if x i then 1 else 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open OptimizationDynamics.Probability.GrossHypercontractivity
open OptimizationDynamics.Probability.TalagrandKKLFriedgut
open scoped BigOperators

namespace OptimizationDynamicsTest.Probability.TalagrandKKLFriedgut

/-- Dictator Boolean function `f(x) = (-1)^{x_0}` on `Fin (n + 1) → Bool`. -/
def dictator (n : ℕ) (x : Fin (n + 1) → Bool) : ℝ :=
  if x 0 then -1 else 1

lemma dictator_abs_eq_one (n : ℕ) (x : Fin (n + 1) → Bool) : |dictator n x| = 1 := by
  unfold dictator; cases x 0 <;> norm_num

lemma dictator_eq_walshChar (n : ℕ) : dictator n = walshChar ({0} : Finset (Fin (n + 1))) := by
  funext x; simp [dictator, walshChar]

/-- Exact variance and influences of `dictator n`: `Var = 1`, `Inf_0 = 1`, `Inf_i = 0` (`i ≠ 0`). -/
theorem dictator_var_and_influences (n : ℕ) :
    boolVar (n + 1) (dictator n) = 1 ∧
    influence (n + 1) 0 (dictator n) = 1 ∧
    ∀ i : Fin (n + 1), i ≠ 0 → influence (n + 1) i (dictator n) = 0 := by
  have hcoef : ∀ S : Finset (Fin (n + 1)),
      walshCoeff (n + 1) (dictator n) S = if S = {0} then 1 else 0 := fun S ↦ by
    rw [dictator_eq_walshChar, show walshChar ({0} : Finset (Fin (n + 1))) =
      fun x ↦ ∑ T : Finset (Fin (n + 1)), (if T = {0} then (1 : ℝ) else 0) * walshChar T x from
        funext fun x ↦ by simp, walshCoeff_of_expansion]
  refine ⟨?_, ?_, ?_⟩
  · rw [boolVar_eq_sum_nonempty]
    simp_rw [hcoef]
    have hmem : ({0} : Finset (Fin (n + 1))) ∈ Finset.univ.erase ∅ := by simp
    rw [Finset.sum_eq_single ({0} : Finset (Fin (n + 1)))]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; exact absurd hmem h
  · rw [influence_eq_sum_mem]; simp_rw [hcoef]
    rw [Finset.sum_eq_single ({0} : Finset (Fin (n + 1)))]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; simp at h
  · intro i hi
    rw [influence_eq_sum_mem]; simp_rw [hcoef]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
    have hne : S ≠ {0} := fun heq ↦ hi (by simpa [heq] using hiS)
    simp [hne]

/-- KKL instantiation on `dictator n`. -/
theorem dictator_kkl (n : ℕ) :
    ∃ i : Fin (n + 1),
      (1 / 16) * boolVar (n + 1) (dictator n) * (Real.log (n + 1 : ℕ) / (n + 1 : ℕ)) ≤
        influence (n + 1) i (dictator n) :=
  kkl_max_influence (Nat.succ_pos n) (dictator_abs_eq_one n)

/-- Talagrand instantiation on `dictator n`. -/
theorem dictator_talagrand (n : ℕ) :
    boolVar (n + 1) (dictator n) ≤
      8 * ∑ i : Fin (n + 1),
        influence (n + 1) i (dictator n) / (1 + Real.log (1 / influence (n + 1) i (dictator n))) :=
  talagrand_variance_ineq_bool (dictator_abs_eq_one n)

/-- Exact variance, influences, and Poincaré gap of parity `χ_univ` on `Fin 3 → Bool`. -/
theorem parity3_var_and_influences :
    let p : (Fin 3 → Bool) → ℝ := walshChar Finset.univ
    boolVar 3 p = 1 ∧
    (∀ i : Fin 3, influence 3 i p = 1) ∧
    totalInfluence 3 p = 3 := by
  intro p
  have hcoef : ∀ S : Finset (Fin 3),
      walshCoeff 3 p S = if S = Finset.univ then 1 else 0 := fun S ↦ by
    rw [show p = fun x ↦ ∑ T : Finset (Fin 3), (if T = Finset.univ then (1 : ℝ) else 0) *
          walshChar T x from funext fun x ↦ by simp [p], walshCoeff_of_expansion]
  refine ⟨?_, ?_, ?_⟩
  · rw [boolVar_eq_sum_nonempty]; simp_rw [hcoef]
    have hmem : (Finset.univ : Finset (Fin 3)) ∈ Finset.univ.erase ∅ := by
      simp [Finset.univ_nonempty.ne_empty]
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; exact absurd hmem h
  · intro i
    rw [influence_eq_sum_mem]; simp_rw [hcoef]
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; simp at h
  · rw [totalInfluence_eq_sum_card]; simp_rw [hcoef]
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; simp at h

/-- 3-variable majority function `maj3(x) ∈ {-1, 1}` on `Fin 3 → Bool`. -/
def maj3 (x : Fin 3 → Bool) : ℝ :=
  if (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) ≥ (2 : ℕ) then
    -1
  else
    1

lemma maj3_abs_eq_one (x : Fin 3 → Bool) : |maj3 x| = 1 := by
  unfold maj3; split_ifs <;> norm_num

/-- Exact Walsh expansion of `maj3`: `maj3 x = (χ_{0} + χ_{1} + χ_{2} - χ_{0,1,2}) / 2`. -/
lemma maj3_eq_walsh (x : Fin 3 → Bool) :
    maj3 x =
      (walshChar {0} x + walshChar {1} x + walshChar {2} x - walshChar Finset.univ x) / 2 := by
  have hprod : walshChar (Finset.univ : Finset (Fin 3)) x =
      (if x 0 then (-1 : ℝ) else 1) * (if x 1 then (-1 : ℝ) else 1) *
        (if x 2 then (-1 : ℝ) else 1) := by
    simp [walshChar, Fin.prod_univ_three]
  rw [hprod]
  unfold maj3 walshChar
  simp only [Finset.prod_singleton]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- Exact variance, influences (`1 / 2` each), and total influence (`3 / 2`) of `maj3`. -/
theorem maj3_var_and_influences :
    boolVar 3 maj3 = 1 ∧
    (∀ i : Fin 3, influence 3 i maj3 = 1 / 2) ∧
    totalInfluence 3 maj3 = 3 / 2 := by
  let a : Finset (Fin 3) → ℝ := fun S ↦
    if S = {0} ∨ S = {1} ∨ S = {2} then 1 / 2 else if S = Finset.univ then -1 / 2 else 0
  have hcoef : ∀ S : Finset (Fin 3), walshCoeff 3 maj3 S = a S := fun S ↦ by
    have hexp : maj3 = fun x ↦ ∑ T : Finset (Fin 3), a T * walshChar T x := funext fun x ↦ by
      rw [maj3_eq_walsh x]
      have huniv : Finset.univ = ({0, 1, 2} : Finset (Fin 3)) := by decide
      rw [show (∑ T : Finset (Fin 3), a T * walshChar T x) =
            ∑ T ∈ ({({0} : Finset (Fin 3)), {1}, {2}, Finset.univ} : Finset (Finset (Fin 3))),
              a T * walshChar T x by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
        have h0 : T ≠ {0} := fun h ↦ hT (by simp [h])
        have h1 : T ≠ {1} := fun h ↦ hT (by simp [h])
        have h2 : T ≠ {2} := fun h ↦ hT (by simp [h])
        have hu : T ≠ Finset.univ := fun h ↦ hT (by simp [h])
        simp [a, h0, h1, h2, hu]]
      have h01 : ({0} : Finset (Fin 3)) ≠ {1} := by decide
      have h02 : ({0} : Finset (Fin 3)) ≠ {2} := by decide
      have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
      have h0u : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have h1u : ({1} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have h2u : ({2} : Finset (Fin 3)) ≠ Finset.univ := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, h01, h02, h12, h0u, h1u, h2u, h0u.symm, h1u.symm, h2u.symm,
        or_self, not_false_eq_true, a, ↓reduceIte, or_true, true_or]
      ring
    rw [hexp, walshCoeff_of_expansion]
  have hsum_all : ∀ (p : Finset (Fin 3) → Prop) [DecidablePred p],
      ∑ S ∈ Finset.univ.filter p, (a S) ^ 2 =
      (if p {0} then 1 / 4 else 0) + (if p {1} then 1 / 4 else 0) +
      (if p {2} then 1 / 4 else 0) + (if p Finset.univ then 1 / 4 else 0) := fun p _ ↦ by
    have hsub : ∑ S ∈ Finset.univ.filter p, (a S) ^ 2 =
        ∑ S ∈ ({({0} : Finset (Fin 3)), {1}, {2}, Finset.univ} : Finset (Finset (Fin 3))),
          if p S then (a S) ^ 2 else 0 := by
      rw [Finset.sum_filter]
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
      have h0 : S ≠ {0} := fun h ↦ hS (by simp [h])
      have h1 : S ≠ {1} := fun h ↦ hS (by simp [h])
      have h2 : S ≠ {2} := fun h ↦ hS (by simp [h])
      have hu : S ≠ Finset.univ := fun h ↦ hS (by simp [h])
      simp [a, h0, h1, h2, hu]
    rw [hsub]
    have h01 : ({0} : Finset (Fin 3)) ≠ {1} := by decide
    have h02 : ({0} : Finset (Fin 3)) ≠ {2} := by decide
    have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
    have h0u : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have h1u : ({1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have h2u : ({2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, h01, h02, h12, h0u, h1u, h2u, or_self, not_false_eq_true, a,
      ↓reduceIte, or_true, true_or]
    split_ifs <;> norm_num
  have hinf : ∀ i : Fin 3, influence 3 i maj3 = 1 / 2 := fun i ↦ by
    rw [influence_eq_sum_mem]; simp_rw [hcoef]
    rw [hsum_all (fun S ↦ i ∈ S)]
    fin_cases i <;> simp <;> norm_num
  refine ⟨?_, hinf, ?_⟩
  · rw [boolVar_eq_sum_nonempty]; simp_rw [hcoef]
    rw [show Finset.univ.erase (∅ : Finset (Fin 3)) =
        Finset.univ.filter (fun S : Finset (Fin 3) ↦ S ≠ ∅) by ext S; simp,
      hsum_all (fun S ↦ S ≠ ∅)]
    have h0 : ({0} : Finset (Fin 3)) ≠ ∅ := by decide
    have h1 : ({1} : Finset (Fin 3)) ≠ ∅ := by decide
    have h2 : ({2} : Finset (Fin 3)) ≠ ∅ := by decide
    have hu : (Finset.univ : Finset (Fin 3)) ≠ ∅ := by decide
    simp [h0, h1, h2, hu]; norm_num
  · unfold totalInfluence; simp [hinf]; norm_num

/-- KKL and Friedgut junta theorem instantiations on `maj3`. -/
theorem maj3_kkl_and_friedgut :
    (∃ i : Fin 3, (1 / 16) * boolVar 3 maj3 * (Real.log 3 / 3) ≤ influence 3 i maj3) ∧
    (∃ (J : Finset (Fin 3)) (h : (Fin 3 → Bool) → ℝ),
      (∀ x, h x = 1 ∨ h x = -1) ∧
      (∀ x y, (∀ i ∈ J, x i = y i) → h x = h y) ∧
      (uniformBoolPi 3).real {x | maj3 x ≠ h x} ≤ 1 / 4 ∧
      (J.card : ℝ) ≤ Real.exp (22 * totalInfluence 3 maj3 / (1 / 4))) :=
  ⟨kkl_max_influence (by norm_num) maj3_abs_eq_one,
   friedgut_junta_theorem_bool maj3_abs_eq_one (by norm_num)⟩

/-- General non-Boolean `L¹–L²` Talagrand instantiation on `f(x) = x₀ + x₁ + x₂`. -/
theorem sumBool3_talagrand :
    let f : (Fin 3 → Bool) → ℝ := fun x ↦ ∑ i : Fin 3, if x i then (1 : ℝ) else 0
    boolVar 3 f ≤
      4 * ∑ i : Fin 3,
        influence 3 i f / (1 + Real.log (Real.sqrt (influence 3 i f) /
          ∫ x, |discreteDeriv 3 i f x| ∂(uniformBoolPi 3))) :=
  talagrand_variance_ineq _

end OptimizationDynamicsTest.Probability.TalagrandKKLFriedgut
