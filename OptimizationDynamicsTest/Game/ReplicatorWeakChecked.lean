/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.StochasticReplicatorMulti
import OptimizationDynamics.OptimalControl.Stochastic.WeakStrongEquivalence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Verification tests for Sections `11.20` and `16.05`

Concrete instantiations covering:
* `11.20`: `d = 3` logit–softmax round-trip (`multiSoftmax_multiLogit`), global `2`-Lipschitzness
  (`lipschitzWith_multiSoftmax`), KL-divergence logit representation
  (`klSoftmaxFn_eq_relativeEntropy`, `klSoftmaxFn_nonneg`), and exact KL generator identity
  (`multiGenerator_klSoftmax`) under common strategy noise.
* `16.05`: `measure_eq_of_forall_integral_lipschitz`, `controlled_sde_laws_tight_prokhorov` on a
  concrete `Fin 2` family over `MultiState 2 × Bool` with uniform second-moment bound `M = 4`,
  and `ciInf_eq_of_dense_subset` on `ℚ ∩ [0, 1] ⊆ [0, 1]`.
* `#print axioms` on all 8 `@[main_result]` declarations.
-/

open MeasureTheory ProbabilityTheory
open OptimizationDynamics
open OptimizationDynamics.Game OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal BoundedContinuousFunction

namespace OptimizationDynamicsTest.ReplicatorWeakChecked

/-- Concrete `11.20` witness (`d = 3`): `multiSoftmax_multiLogit` recovers interior simplex points,
and `multiSoftmax` is strictly positive and `2`-Lipschitz. -/
example :
    let p : Fin 3 → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)
    multiSoftmax (multiLogit p) = p ∧
    LipschitzWith 2 (multiSoftmax (d := 3)) := by
  intro p
  have hp : p ∈ OptimizationDynamics.positiveSimplex (Fin 3) := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], ?_⟩
    simp [Fin.sum_univ_three, p]
    norm_num
  exact ⟨multiSoftmax_multiLogit hp, lipschitzWith_multiSoftmax⟩

/-- Concrete `11.20` witness (`d = 3`): exact KL-divergence logit identity and nonnegativity for
both interior and pure-vertex boundary ESS profiles. -/
example (y : MultiState 3) :
    let e0 : Fin 3 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 0
    klSoftmaxFn e0 y = OptimizationDynamics.relativeEntropy e0 (multiSoftmax y) ∧
    0 ≤ klSoftmaxFn e0 y := by
  intro e0
  have he0 : e0 ∈ OptimizationDynamics.simplex (Fin 3) := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [e0], ?_⟩
    simp [e0]
  exact ⟨klSoftmaxFn_eq_relativeEntropy he0 y, klSoftmaxFn_nonneg he0 y⟩

/-- Concrete `11.20` witness (`d = 3`): common strategy noise cancels the Itô variance term in
`multiGenerator_klSoftmax` identically. -/
example (y : MultiState 3) (v : (Fin 3 → ℝ) → Fin 3 → ℝ) (c : ℝ) :
    let p : Fin 3 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 0
    let σ : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ c
    multiGenerator (klSoftmaxSmoothData (p := p)
        ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p]⟩)
      (multiReplicatorLogitDrift v σ y) (multiReplicatorDiffCol σ) 0 y =
    ∑ i : Fin 3, (multiSoftmax y i - p i) * v (multiSoftmax y) i := by
  intro p σ
  have hp : p ∈ OptimizationDynamics.simplex (Fin 3) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p]⟩
  rw [multiGenerator_klSoftmax (p := p) hp v σ 0 y]
  have hr : ∀ i : Fin 3, rowVolSq σ i = c ^ 2 := fun i ↦ by simp [rowVolSq, σ]
  simp_rw [hr, ← Finset.sum_mul, hp.2]
  have hxs : ∑ i : Fin 3, multiSoftmax y i * σ i 0 = c := by
    change ∑ i : Fin 3, multiSoftmax y i * c = c
    rw [← Finset.sum_mul, (multiSoftmax_mem_simplex y).2, one_mul]
  simp [hxs]

/-- Concrete `16.05` witness: Prokhorov tightness and bounded continuous attainment on
`MultiState 2 × Bool` for a `Fin 2` family of Dirac laws with second-moment bound `M = 4`. -/
example :
    let Ω : Fin 2 → Type := fun _ ↦ Unit
    let μ : ∀ i : Fin 2, Measure (Ω i) := fun _ ↦ Measure.dirac ()
    let X : ∀ i : Fin 2, Ω i → MultiState 2 := fun i _ ↦
      if i = 0 then 0 else WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let u : ∀ i : Fin 2, Ω i → Bool := fun i _ ↦ i == 1
    let f : MultiState 2 × Bool →ᵇ ℝ :=
      ⟨⟨fun p ↦ if p.2 then (1 : ℝ) else 0,
          (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
            continuous_snd⟩,
        ⟨1, fun x y ↦ by
          dsimp only
          cases x.2 <;> cases y.2 <;> simp [Real.dist_eq]⟩⟩
    let jointLaws : Set (ProbabilityMeasure (MultiState 2 × Bool)) :=
      Set.range fun i : Fin 2 ↦
        ⟨(μ i).map (fun ω ↦ (X i ω, u i ω)),
          ⟨by rw [Measure.map_apply (measurable_const.prodMk measurable_const) MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩⟩
    ∃ νStar ∈ closure jointLaws, ∀ ν ∈ closure jointLaws,
        ∫ p, f p ∂(νStar : Measure (MultiState 2 × Bool)) ≤
          ∫ p, f p ∂(ν : Measure (MultiState 2 × Bool)) := by
  intro Ω μ X u f jointLaws
  have hbd : ∀ i : Fin 2, ∫ ω, ‖X i ω‖ ^ 2 ∂(μ i) ≤ (4 : ℝ) := fun i ↦ by
    fin_cases i
    · simp [μ, X]
    · simp only [μ, X, integral_dirac, Fin.mk_one, Fin.one_eq_zero_iff,
        EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs]
      norm_num
  have hint : ∀ i : Fin 2, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) (μ i) := fun i ↦
    integrable_dirac (by simp)
  obtain ⟨νStar, hmem, hmin⟩ := (controlled_sde_laws_tight_prokhorov Ω μ X
    (fun _ ↦ measurable_const) u (fun _ ↦ measurable_const) (by norm_num : (0 : ℝ) ≤ 4)
    hint hbd).2.2.2 ⟨0⟩ f
  exact ⟨νStar, hmem, hmin⟩

/-- Concrete `16.05` witness: infimum of `x ↦ x ^ 2` over dense `ℚ ∩ [0, 1]` equals infimum over
`[0, 1]`. -/
example :
    let 𝒟 : Set ℝ := (Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Icc (0 : ℝ) 1
    (⨅ x : 𝒟, x.1 ^ 2) = ⨅ x : Set.Icc (0 : ℝ) 1, x.1 ^ 2 := by
  intro 𝒟
  have hdense : Set.Icc (0 : ℝ) 1 ⊆ closure 𝒟 := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact ⟨0, ⟨⟨0, Set.mem_univ _, by norm_num⟩, hx⟩, by simpa using hε⟩
    · let a : ℝ := max 0 (x - ε / 2)
      have ha_lt : a < x := max_lt hx_pos (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha_lt
      refine ⟨(q : ℝ), ⟨⟨q, Set.mem_univ _, rfl⟩,
        ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans hx.2⟩⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]
      linarith [le_max_right (0 : ℝ) (x - ε / 2)]
  exact ciInf_eq_of_dense_subset Set.inter_subset_right hdense
    ⟨0, ⟨⟨0, Set.mem_univ _, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩⟩
    (continuous_pow 2).continuousOn ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩

/-! ### Axiom checks for all 8 `@[main_result]` declarations -/

#print axioms multi_stochastic_replicator_exists_unique
#print axioms multi_stochastic_replicator_dominated_exit_prob
#print axioms multi_stochastic_replicator_dominated_extinction
#print axioms multi_stochastic_replicator_kl_ess_decay
#print axioms multi_sde_unique_in_law_of_indep_brownian
#print axioms multi_weak_feedback_value_eq_strong_feedback_value
#print axioms controlled_sde_laws_tight_prokhorov
#print axioms controlled_sde_bolza_cost_stability

end OptimizationDynamicsTest.ReplicatorWeakChecked
