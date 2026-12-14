/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

import OptimizationDynamics.Meta.Provenance

/-!
# The prophet inequality

A *prophet* who sees the realizations of random variables `X 0, …, X (n - 1)` collects
`E[max_i X i]`; a *gambler* who observes them one by one must decide at once whether to stop and
collect the current value. The engine of the analysis is the threshold decomposition

`max_i a_i ≤ τ + ∑_i (a_i - τ)⁺`,

which after integration bounds the prophet's reward by a threshold plus the expected overflows,

`E[max_i X i] ≤ τ + ∑_i E[(X i - τ)⁺]`,

for every threshold `τ` and without any independence assumption. For independent random variables
the *threshold rule* (stop at the first value exceeding `τ`) earns at least
`τ q + (1 - q) (E[max_i X i] - τ)`, where `q` is the probability that some value exceeds `τ`; the
choice `τ = E[max_i X i] / 2` gives the prophet inequality `E[max_i X i] ≤ 2 E[reward]`.

## Main definitions

* `OptimizationDynamics.thresholdReward X τ`: the reward of the threshold rule.

## Main results

* `OptimizationDynamics.le_add_sum_posPart` and `OptimizationDynamics.sup'_le_add_sum_posPart`
  give the pointwise decomposition.
* `OptimizationDynamics.prophetValue_thresholdUpperBound`: the prophet upper bound for
  integrable random variables on a probability space, and
  `OptimizationDynamics.sum_mul_sup'_le_add_sum_sum_mul_posPart` for finitely many weighted
  scenarios.
* `OptimizationDynamics.integral_thresholdReward_ge`: the threshold rule for an arbitrary threshold.
* `OptimizationDynamics.prophetInequality_halfGuarantee`: the prophet inequality.

## Implementation notes

Nonnegativity of the `X i` is not needed: the gambler who never stops receives `0`.

## References

* [R. Kleinberg and S. M. Weinberg, *Matroid prophet inequalities*][kleinberg2012] (the threshold
  `E[max_i X i] / 2`).
* [E. Samuel-Cahn, *Comparison of threshold stop rules and maximum for independent nonnegative
  random variables*][samuelcahn1984] (a median threshold; the inequality goes back to Krengel,
  Sucheston and Garling).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι]

/-- **Threshold decomposition.** Each value is at most the threshold plus the total overflow
above it. -/
theorem le_add_sum_posPart (a : ι → ℝ) (τ : ℝ) (j : ι) :
    a j ≤ τ + ∑ i, max (a i - τ) 0 := by
  have h1 : a j ≤ τ + max (a j - τ) 0 := by
    have := le_max_left (a j - τ) 0
    linarith
  have h2 : max (a j - τ) 0 ≤ ∑ i, max (a i - τ) 0 :=
    single_le_sum (f := fun i ↦ max (a i - τ) 0) (fun i _ ↦ le_max_right _ _) (mem_univ j)
  linarith

/-- **Threshold decomposition of the maximum.** -/
theorem sup'_le_add_sum_posPart [Nonempty ι] (a : ι → ℝ) (τ : ℝ) :
    univ.sup' univ_nonempty a ≤ τ + ∑ i, max (a i - τ) 0 :=
  sup'_le _ _ fun j _ ↦ le_add_sum_posPart a τ j

/-- **The prophet upper bound.** For integrable random variables `X i` on a probability space and
every threshold `τ`, `E[max_i X i] ≤ τ + ∑_i E[(X i - τ)⁺]`. No independence is assumed. -/
@[main_result, folklore]
theorem prophetValue_thresholdUpperBound [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : ∀ i, Integrable (X i) P)
    (τ : ℝ) :
    ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂P ≤ τ + ∑ i, ∫ ω, max (X i ω - τ) 0 ∂P := by
  have hsup : Integrable (univ.sup' univ_nonempty X) P :=
    sup'_induction (p := fun f ↦ Integrable f P) univ_nonempty X (fun _ hf _ hg ↦ hf.sup hg)
      fun i _ ↦ hX i
  have hfun : univ.sup' univ_nonempty X = fun ω ↦ univ.sup' univ_nonempty (fun i ↦ X i ω) :=
    funext fun ω ↦ Finset.sup'_apply _ _ _
  have hpos : ∀ i, Integrable (fun ω ↦ max (X i ω - τ) 0) P := fun i ↦
    ((hX i).sub (integrable_const τ)).pos_part
  calc ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂P
      ≤ ∫ ω, (τ + ∑ i, max (X i ω - τ) 0) ∂P := by
        refine integral_mono (hfun ▸ hsup)
          ((integrable_const τ).add (integrable_finsetSum _ fun i _ ↦ hpos i)) fun ω ↦ ?_
        exact sup'_le_add_sum_posPart (fun i ↦ X i ω) τ
    _ = τ + ∑ i, ∫ ω, max (X i ω - τ) 0 ∂P := by
        rw [integral_add (integrable_const τ) (integrable_finsetSum _ fun i _ ↦ hpos i),
          integral_finsetSum _ fun i _ ↦ hpos i]
        simp

/-- **The prophet upper bound for finitely many weighted scenarios.** For weights `w ω ≥ 0` with
`∑ w = 1`, `∑_ω w ω max_i X i ω ≤ τ + ∑_i ∑_ω w ω (X i ω - τ)⁺`. -/
theorem sum_mul_sup'_le_add_sum_sum_mul_posPart [Nonempty ι] {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (X : ι → Ω → ℝ) (τ : ℝ) :
    ∑ ω, w ω * univ.sup' univ_nonempty (fun i ↦ X i ω) ≤
      τ + ∑ i, ∑ ω, w ω * max (X i ω - τ) 0 := by
  calc ∑ ω, w ω * univ.sup' univ_nonempty (fun i ↦ X i ω)
      ≤ ∑ ω, w ω * (τ + ∑ i, max (X i ω - τ) 0) :=
        sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (sup'_le_add_sum_posPart (fun i ↦ X i ω) τ) (hw0 ω)
    _ = τ + ∑ i, ∑ ω, w ω * max (X i ω - τ) 0 := by
        simp_rw [mul_add, mul_sum]
        rw [sum_add_distrib, ← sum_mul, hw1, one_mul, sum_comm]

/-! ### The threshold rule -/

section Threshold

/-- Exactly one index is the first one satisfying a predicate, if any does. -/
theorem sum_ite_and_forall_lt_not {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∑ i, (if p i ∧ ∀ j < i, ¬ p j then (1 : ℝ) else 0) = if ∃ i, p i then 1 else 0 := by
  classical
  by_cases h : ∃ i, p i
  · rw [ite_eq_left h]
    have hne : (univ.filter p).Nonempty := ⟨_, mem_filter.2 ⟨mem_univ _, h.choose_spec⟩⟩
    set k := (univ.filter p).min' hne
    have hk : p k := (mem_filter.1 ((univ.filter p).min'_mem hne)).2
    have hmin : ∀ j, p j → k ≤ j := fun j hj ↦ (univ.filter p).min'_le j (by simpa using hj)
    rw [sum_eq_single k]
    · rw [ite_eq_left ⟨hk, fun j hj hpj ↦ (hmin j hpj).not_gt hj⟩]
    · intro i _ hik
      rw [ite_eq_right]
      rintro ⟨hpi, hlt⟩
      exact hlt k (lt_of_le_of_ne (hmin i hpi) (Ne.symm hik)) hk
    · simp
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i _ ↦ ite_eq_right fun hi ↦ h ⟨i, hi.1⟩

variable {Ω : Type*} {n : ℕ}

/-- The reward of the *threshold rule* with threshold `τ`: observe `X 0, X 1, …` in order and stop
at the first `i` with `X i > τ`, collecting `X i` (and nothing if no value exceeds `τ`). -/
noncomputable def thresholdReward (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) : ℝ :=
  ∑ i, if τ < X i ω ∧ ∀ j < i, X j ω ≤ τ then X i ω else 0

/-- The threshold reward splits into the threshold, collected if some value exceeds it, and the
overflows `(X i - τ)⁺` of the indices reached by the rule. -/
theorem thresholdReward_eq (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    thresholdReward X τ ω = τ * (if ∃ i, τ < X i ω then 1 else 0) +
      ∑ i, if ∀ j < i, X j ω ≤ τ then max (X i ω - τ) 0 else 0 := by
  classical
  have hfirst := sum_ite_and_forall_lt_not (fun i ↦ τ < X i ω)
  simp only [not_lt] at hfirst
  rw [← hfirst, mul_sum, ← sum_add_distrib, thresholdReward]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hA : ∀ j < i, X j ω ≤ τ
  · rw [ite_eq_left hA]
    by_cases hτ : τ < X i ω
    · rw [ite_eq_left ⟨hτ, hA⟩, ite_eq_left ⟨hτ, hA⟩, max_eq_left (sub_nonneg.2 hτ.le)]
      ring
    · rw [ite_eq_right fun h ↦ hτ h.1, ite_eq_right fun h ↦ hτ h.1,
        max_eq_right (sub_nonpos.2 (not_lt.1 hτ))]
      ring
  · rw [ite_eq_right hA, ite_eq_right fun h ↦ hA h.2, ite_eq_right fun h ↦ hA h.2]
    ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}

theorem measurableSet_forall_lt_le (hmeas : ∀ i, Measurable (X i)) (τ : ℝ) (i : Fin n) :
    MeasurableSet {ω | ∀ j < i, X j ω ≤ τ} := by
  have : {ω | ∀ j < i, X j ω ≤ τ} = ⋂ j, ⋂ (_ : j < i), {ω | X j ω ≤ τ} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (hmeas j) measurable_const

omit [IsProbabilityMeasure P] in
/-- Under independence, the overflow at index `i` is independent of the event that the rule has
not stopped before `i`. -/
theorem integral_indicator_posPart_eq (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (τ : ℝ) (i : Fin n) :
    ∫ ω, {ω | ∀ j < i, X j ω ≤ τ}.indicator (fun ω ↦ max (X i ω - τ) 0) ω ∂P =
      P.real {ω | ∀ j < i, X j ω ≤ τ} * ∫ ω, max (X i ω - τ) 0 ∂P := by
  classical
  set S : Finset (Fin n) := univ.filter (· < i)
  set T : Finset (Fin n) := {i}
  have hST : Disjoint S T := by
    simp only [S, T, disjoint_singleton_right, mem_filter, mem_univ, true_and, lt_irrefl,
      not_false_eq_true]
  have hindep := hind.indepFun_finset S T hST hmeas
  set g₁ : (S → ℝ) → ℝ := fun v ↦ if ∀ j, v j ≤ τ then 1 else 0
  set g₂ : (T → ℝ) → ℝ := fun v ↦ max (v ⟨i, mem_singleton_self i⟩ - τ) 0
  have hg₁ : Measurable g₁ := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {v : S → ℝ | ∀ j, v j ≤ τ} = ⋂ j, {v | v j ≤ τ} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const
  have hg₂ : Measurable g₂ := by
    change Measurable fun v : T → ℝ ↦ max (v ⟨i, mem_singleton_self i⟩ - τ) 0
    fun_prop
  have hA : ∀ ω, (∀ j : S, X j ω ≤ τ) ↔ ∀ j < i, X j ω ≤ τ := fun ω ↦
    ⟨fun h j hj ↦ h ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩, fun h j ↦ h j (mem_filter.1 j.2).2⟩
  have hprod := hindep.integral_comp_mul_comp (f := g₁) (g := g₂)
    (by fun_prop) (by fun_prop) hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable
  have h1 : (g₁ ∘ fun ω (j : S) ↦ X j ω) * (g₂ ∘ fun ω (j : T) ↦ X j ω) =
      {ω | ∀ j < i, X j ω ≤ τ}.indicator (fun ω ↦ max (X i ω - τ) 0) := by
    ext ω
    simp only [Pi.mul_apply, Function.comp_apply, g₁, g₂, Set.indicator_apply,
      Set.mem_ofPred_eq]
    by_cases h : ∀ j < i, X j ω ≤ τ
    · rw [ite_eq_left ((hA ω).2 h), ite_eq_left h, one_mul]
    · rw [ite_eq_right (mt (hA ω).1 h), ite_eq_right h, zero_mul]
  have h2 : (g₁ ∘ fun ω (j : S) ↦ X j ω) = {ω | ∀ j < i, X j ω ≤ τ}.indicator 1 := by
    ext ω
    simp only [Function.comp_apply, g₁, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h : ∀ j < i, X j ω ≤ τ
    · rw [ite_eq_left ((hA ω).2 h), ite_eq_left h]
    · rw [ite_eq_right (mt (hA ω).1 h), ite_eq_right h]
  rw [h1, h2, integral_indicator_one (measurableSet_forall_lt_le hmeas τ i)] at hprod
  exact hprod

/-- **The threshold rule against the prophet.** For independent integrable random variables and
every threshold `τ`, the threshold rule earns at least `τ q + (1 - q) (E[max_i X i] - τ)`, where
`q` is the probability that some value exceeds `τ`. -/
theorem integral_thresholdReward_ge [NeZero n] (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) P) (hind : iIndepFun X P) (τ : ℝ) :
    τ * P.real {ω | ∃ i, τ < X i ω} + (1 - P.real {ω | ∃ i, τ < X i ω}) *
        (∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂P - τ) ≤
      ∫ ω, thresholdReward X τ ω ∂P := by
  set E : Set Ω := {ω | ∃ i, τ < X i ω}
  have hE : MeasurableSet E := by
    have : E = ⋃ i, {ω | τ < X i ω} := by ext; simp [E]
    rw [this]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (hmeas i)
  have hpos : ∀ i, Integrable (fun ω ↦ max (X i ω - τ) 0) P := fun i ↦
    ((hint i).sub (integrable_const τ)).pos_part
  -- The integral of the threshold reward.
  have hR : ∫ ω, thresholdReward X τ ω ∂P = τ * P.real E +
      ∑ i, P.real {ω | ∀ j < i, X j ω ≤ τ} * ∫ ω, max (X i ω - τ) 0 ∂P := by
    have hfun : (fun ω ↦ thresholdReward X τ ω) = fun ω ↦ τ * E.indicator 1 ω +
        ∑ i, {ω | ∀ j < i, X j ω ≤ τ}.indicator (fun ω ↦ max (X i ω - τ) 0) ω := by
      ext ω
      rw [thresholdReward_eq]
      congr 1
      · simp [E, Set.indicator_apply]
      · exact sum_congr rfl fun i _ ↦ by simp [Set.indicator_apply]
    have h1 : Integrable (fun ω ↦ τ * E.indicator (1 : Ω → ℝ) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hE).const_mul τ
    have h2 : ∀ i, Integrable
        ({ω | ∀ j < i, X j ω ≤ τ}.indicator (fun ω ↦ max (X i ω - τ) 0)) P := fun i ↦
      (hpos i).indicator (measurableSet_forall_lt_le hmeas τ i)
    rw [hfun, integral_add h1 (integrable_finsetSum _ fun i _ ↦ h2 i), integral_const_mul,
      integral_indicator_one hE, integral_finsetSum _ fun i _ ↦ h2 i]
    simp_rw [integral_indicator_posPart_eq hmeas hind τ]
  -- The rule reaches every index with probability at least `1 - q`.
  have hcompl : P.real {ω | ∀ j, X j ω ≤ τ} = 1 - P.real E := by
    have : {ω | ∀ j, X j ω ≤ τ} = Eᶜ := by ext; simp [E]
    rw [this, measureReal_compl hE, probReal_univ]
  have hreach : ∀ i, 1 - P.real E ≤ P.real {ω | ∀ j < i, X j ω ≤ τ} := fun i ↦ by
    rw [← hcompl]
    exact measureReal_mono fun ω hω j _ ↦ hω j
  have hq : 0 ≤ 1 - P.real E := by rw [← hcompl]; exact measureReal_nonneg
  have hub := prophetValue_thresholdUpperBound hint τ
  rw [hR]
  have : (1 - P.real E) * (∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂P - τ) ≤
      ∑ i, P.real {ω | ∀ j < i, X j ω ≤ τ} * ∫ ω, max (X i ω - τ) 0 ∂P := by
    calc (1 - P.real E) * (∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂P - τ)
        ≤ (1 - P.real E) * ∑ i, ∫ ω, max (X i ω - τ) 0 ∂P :=
          mul_le_mul_of_nonneg_left (by linarith) hq
      _ = ∑ i, (1 - P.real E) * ∫ ω, max (X i ω - τ) 0 ∂P := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hreach i)
          (integral_nonneg fun ω ↦ le_max_right _ _)
  linarith

/-- **The prophet inequality.** For independent integrable random variables `X 0, …, X (n - 1)`,
the threshold rule with threshold `τ = E[max_i X i] / 2` (stop at the first value exceeding `τ`)
earns at least half of what a prophet who knows all values earns:
`E[max_i X i] ≤ 2 E[reward]`. This generalizes the rank-one case of [kleinberg2012] (threshold
`E[max_i X i] / 2`, Section 1; proof in Section 3.1, which stops at the first `X i ≥ T`): the
variables need not be nonnegative (the gambler who never stops receives `0`), and integrability
replaces `E[max_i X i] < ∞`. The optimality of the constant `2` ([kleinberg2012], Section 5) is
not formalized here. -/
@[main_result, cite kleinberg2012 "Sections 1 and 3.1 (arXiv v1)" (relation := generalizes)]
theorem prophetInequality_halfGuarantee [NeZero n]
    (hmeas : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) P) (hind : iIndepFun X P) :
    ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂P ≤
      2 * ∫ ω, thresholdReward X ((∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂P) / 2) ω ∂P := by
  have := integral_thresholdReward_ge hmeas hint hind
    ((∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂P) / 2)
  linarith

end Threshold

@[deprecated (since := "2026-12-13")]
alias integral_sup'_le_two_mul_integral_thresholdReward :=
  OptimizationDynamics.prophetInequality_halfGuarantee

@[deprecated (since := "2026-12-13")]
alias integral_sup'_le_add_sum_integral_posPart :=
  OptimizationDynamics.prophetValue_thresholdUpperBound

end OptimizationDynamics
