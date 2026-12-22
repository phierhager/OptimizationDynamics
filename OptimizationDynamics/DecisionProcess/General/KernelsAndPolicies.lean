/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Graph
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.Sufficiency
import OptimizationDynamics.DecisionProcess.General.OccupancyFlow

/-!
# State-dependent actions, distributional kernels, and randomized policies (`14.03`–`14.05`)

This module upgrades Section 14 entries `14.03`, `14.04`, and `14.05` at full measurable /
Polish Standard-Borel generality strictly inside `OptimizationDynamics/DecisionProcess/General/`:

1. **State-dependent admissible action sets (`14.03`, `[bertsekas1978]`)**:
   * `admissibleFiber D s := {a | (s, a) ∈ D}` representing state-dependent feasible sets
     generalizing finite dependent types `A s`.
   * `exists_measurable_admissible_selector`: Kuratowski–Ryll-Nardzewski measurable selection of
     everywhere admissible actions and admissible deterministic kernel embedding.
   * `GeneralMDP.restrictAdmissible` and `GeneralMDP.optimalValueBM_le_restrictAdmissible`:
     tightening `Γ(s)` to a nonempty compact Effros-measurable subset `Γ'(s) ⊆ Γ(s)` preserves
     full-history admissibility and can only increase optimal cost.

2. **Distributional reward/cost and joint transition kernels (`14.04`, `[bellemare2017]`)**:
   * `DistributionalMDP S A`: joint Markov kernel `jointTransition : Kernel (S × A) (ℝ × S)`
     producing both the reward/cost distribution kernel `costRewardKernel` and the state
     transition kernel `transition`, with uniformly bounded a.e. support.
   * `DistributionalMDP.toGeneralMDP`: exact mean-cost recovery into `GeneralMDP S A`.
   * `DistributionalMDP.secondMomentOperator` and `secondMomentOperator_contracting`: exact
     `γ²`-contraction of the distributional second-moment Bellman operator and nonnegativity of
     the resulting return variance (`policyVariance_nonneg`).
   * `DistributionalMDP.distributionalBellman_mean_eq`: exact pushforward distributional Bellman
     update `T^κ_dist Z` whose first moment equals the classical Bellman expectation operator.
   * `DistributionalMDP.riskSensitiveOperator_contracting`: `γ`-contraction of the entropic
     risk-sensitive Bellman operator in `BoundedMeasurable S`.

3. **Unified measurable/Polish randomized policies (`14.05`, `[bertsekas1978]`)**:
   * `convexMixtureKernel` and `policyOperatorBM_convexMixture`: pointwise mixture of stationary
     randomized Markov kernels.
   * `randomized_history_realization_invariance`: exact Kuhn-type stationary realization of any
     admissible full-history randomized policy preserving occupation measure and return.
   * `convex_achievable_discountedReturn`: convexity of the set of discounted expected returns
     achievable by admissible stationary randomized Markov policies (proved via occupation-measure
     convexity and disintegration, since pointwise kernel mixtures are not affine in return).
   * `optimal_deterministic_le_every_randomized`: sufficiency of a measurable deterministic
     stationary policy over all admissible randomized stationary and full-history policies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

/-! ### Part 1: State-dependent admissible action sets (`14.03`) -/

/-- State-dependent admissible action fiber `{a | (s, a) ∈ D}` induced by a constraint set
`D : Set (S × A)`, generalizing finite dependent action types `A s`. -/
def admissibleFiber {S A : Type*} (D : Set (S × A)) (s : S) : Set A :=
  {a : A | (s, a) ∈ D}

@[simp] theorem mem_admissibleFiber {S A : Type*} {D : Set (S × A)} {s : S} {a : A} :
    a ∈ admissibleFiber D s ↔ (s, a) ∈ D := Iff.rfl

/-- **Measurable selection of state-dependent admissible actions (`14.03`).** On an arbitrary
measurable state space `S` and Polish Borel action space `A`, every nonempty compact
Effros-measurable admissible correspondence `Γ : S → Set A` admits a measurable selector `f`
whose deterministic kernel concentrates unit mass on `Γ s` at every state [bertsekas1978].
This differs from [bertsekas1978] by assuming compact Effros-measurable fibers in a Polish
Borel space rather than analytic sets with universally measurable selection. -/
@[main_result, cite bertsekas1978 "Proposition 7.50" (relation := adapted)]
theorem exists_measurable_admissible_selector {S A : Type*}
    [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [PolishSpace A]
    (Γ : S → Set A)
    (hne : ∀ s, (Γ s).Nonempty)
    (hcomp : ∀ s, IsCompact (Γ s))
    (heff : Correspondence.IsEffrosMeasurable Γ) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ Γ s) ∧
      (∀ s, (Kernel.deterministic f hf) s (Γ s) = 1) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    hcomp hne heff
    (fun _ ↦ measurable_const : ∀ _ : A, Measurable fun _ : S ↦ (0 : ℝ))
    (fun _ ↦ continuous_const)
  have hmem : ∀ s, f s ∈ Γ s := fun s ↦ (hmin s).1
  refine ⟨f, hf, hmem, fun s ↦ ?_⟩
  rw [Kernel.deterministic_apply,
    Measure.dirac_apply' _ (hcomp s).isClosed.measurableSet,
    Set.indicator_of_mem (hmem s)]
  rfl

namespace GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Measurability of the admissible state-action graph `{p : S × A | p.2 ∈ M.admissible p.1}`. -/
theorem measurableSet_admissible_graph [BorelSpace A] [PolishSpace A] :
    MeasurableSet {p : S × A | p.2 ∈ M.admissible p.1} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  exact M.isEffrosMeasurable_admissible.measurableSet_graph M.nonempty_admissible
    (fun s ↦ (M.isCompact_admissible s).isClosed)

/-- Restrict a `GeneralMDP S A` to a tighter state-dependent admissible correspondence
`Γ' s ⊆ M.admissible s`, keeping the same transition kernel, cost, and discount. -/
def restrictAdmissible (Γ' : S → Set A)
    (hne : ∀ s, (Γ' s).Nonempty)
    (hcomp : ∀ s, IsCompact (Γ' s))
    (heff : Correspondence.IsEffrosMeasurable Γ') : GeneralMDP S A where
  toControlledMarkovProcess := M.toControlledMarkovProcess
  admissible := Γ'
  nonempty_admissible := hne
  isCompact_admissible := hcomp
  isEffrosMeasurable_admissible := heff
  cost := M.cost
  measurable_cost := M.measurable_cost
  bounded_cost := M.bounded_cost
  discount := M.discount
  discount_lt_one := M.discount_lt_one

/-- Every policy admissible for a restricted MDP is admissible for the original MDP. -/
theorem isAdmissiblePolicy_of_restrictAdmissible
    {Γ' : S → Set A}
    (hne : ∀ s, (Γ' s).Nonempty)
    (hcomp : ∀ s, IsCompact (Γ' s))
    (heff : Correspondence.IsEffrosMeasurable Γ')
    (hsub : ∀ s, Γ' s ⊆ M.admissible s)
    {π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A)}
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (hπ : (M.restrictAdmissible Γ' hne hcomp heff).IsAdmissiblePolicy π) :
    M.IsAdmissiblePolicy π := by
  refine ⟨fun s ↦ ?_, fun n h s ↦ ?_⟩
  · exact le_antisymm (prob_le_one) (by rw [← hπ.1 s]; exact measure_mono (hsub s))
  · exact le_antisymm (prob_le_one) (by rw [← hπ.2 n h s]; exact measure_mono (hsub s))

/-- **Monotonicity under state-dependent action restriction (`14.03`).** Tightening admissible
actions to `Γ'(s) ⊆ Γ(s)` can only increase the optimal discounted cost pointwise
[bertsekas1978]. This differs from [bertsekas1978] by assuming Carathéodory cost and
setwise-continuous kernels on arbitrary measurable state spaces. -/
@[main_result, cite bertsekas1978 "Chapter 8, Borel models" (relation := adapted)]
theorem optimalValueBM_le_restrictAdmissible [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {Γ' : S → Set A}
    (hne : ∀ s, (Γ' s).Nonempty)
    (hcomp : ∀ s, IsCompact (Γ' s))
    (heff : Correspondence.IsEffrosMeasurable Γ')
    (hsub : ∀ s, Γ' s ⊆ M.admissible s) :
    M.optimalValueBM hcost_cont hker ≤
      (M.restrictAdmissible Γ' hne hcomp heff).optimalValueBM hcost_cont hker := by
  let M' := M.restrictAdmissible Γ' hne hcomp heff
  have hT_le (v : BoundedMeasurable S) :
      M.bellmanOperatorBM hcost_cont hker v ≤ M'.bellmanOperatorBM hcost_cont hker v := by
    intro s
    refine le_csInf ((hne s).image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
      (M.continuous_actionValue_right hcost_cont hker v s).continuousOn).bddBelow
      ⟨a, hsub s ha, rfl⟩
  have hind (n : ℕ) :
      (M.bellmanOperatorBM hcost_cont hker)^[n] 0 ≤
        (M'.bellmanOperatorBM hcost_cont hker)^[n] 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hT_le _).trans (by
        intro s
        have hcv : ContinuousOn (fun a ↦ M'.actionValue
            ((M'.bellmanOperatorBM hcost_cont hker)^[n] 0) s a) (M'.admissible s) :=
          (M'.continuous_actionValue_right hcost_cont hker _ s).continuousOn
        obtain ⟨av, hav, hmin⟩ :=
          (M'.isCompact_admissible s).exists_isMinOn (M'.nonempty_admissible s) hcv
        have hmv : M'.bellmanFun ((M'.bellmanOperatorBM hcost_cont hker)^[n] 0) s =
            M'.actionValue ((M'.bellmanOperatorBM hcost_cont hker)^[n] 0) s av :=
          (show IsLeast (M'.actionValue ((M'.bellmanOperatorBM hcost_cont hker)^[n] 0) s ''
              M'.admissible s) _ from
            ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmin hb⟩).csInf_eq
        change M'.bellmanFun ((M.bellmanOperatorBM hcost_cont hker)^[n] 0) s ≤
          M'.bellmanFun ((M'.bellmanOperatorBM hcost_cont hker)^[n] 0) s
        rw [hmv]
        refine (csInf_le ((M'.isCompact_admissible s).image_of_continuousOn
          (M'.continuous_actionValue_right hcost_cont hker _ s).continuousOn).bddBelow
          ⟨av, hav, rfl⟩).trans ?_
        dsimp only [actionValue]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (integral_mono
            (((M.bellmanOperatorBM hcost_cont hker)^[n] 0).integrable (M'.transition (s, av)))
            (((M'.bellmanOperatorBM hcost_cont hker)^[n] 0).integrable (M'.transition (s, av))) ih)
          M'.discount_nonneg) _)
  have ht1 := (M.bellmanOperatorBM_contracting hcost_cont hker).tendsto_iterate_fixedPoint 0
  have ht2 := (M'.bellmanOperatorBM_contracting hcost_cont hker).tendsto_iterate_fixedPoint 0
  have hpt {f : ℕ → BoundedMeasurable S} {v : BoundedMeasurable S}
      (hf : Tendsto f atTop (𝓝 v)) (s : S) : Tendsto (fun n ↦ f n s) atTop (𝓝 (v s)) := by
    rw [Metric.tendsto_atTop] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt ((f n - v).abs_apply_le_norm s)
        (by simpa only [dist_eq_norm] using hN n hn)⟩
  intro s
  exact le_of_tendsto_of_tendsto (hpt ht1 s) (hpt ht2 s) (Eventually.of_forall fun n ↦ hind n s)

/-! ### Part 3: Unified measurable/Polish randomized policies (`14.05`) -/

/-- Pointwise convex mixture `α κ₁ + (1 - α) κ₂` of two stationary randomized Markov
kernels. -/
noncomputable def convexMixtureKernel (α : ℝ)
    (κ₁ κ₂ : Kernel S A) : Kernel S A where
  toFun s := ENNReal.ofReal α • κ₁ s + ENNReal.ofReal (1 - α) • κ₂ s
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    change Measurable fun s ↦
      ENNReal.ofReal α * κ₁ s B + ENNReal.ofReal (1 - α) * κ₂ s B
    exact ((κ₁.measurable_coe hB).const_mul _).add ((κ₂.measurable_coe hB).const_mul _)

omit [TopologicalSpace A] in
theorem isMarkovKernel_convexMixtureKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (κ₁ κ₂ : Kernel S A) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (convexMixtureKernel α κ₁ κ₂) := ⟨fun s ↦ ⟨by
  change (ENNReal.ofReal α • κ₁ s + ENNReal.ofReal (1 - α) • κ₂ s) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1)]
  simp⟩⟩

theorem isAdmissibleStationary_convexMixture {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {κ₁ κ₂ : Kernel S A} (h₁ : M.IsAdmissibleStationary κ₁)
    (h₂ : M.IsAdmissibleStationary κ₂) :
    M.IsAdmissibleStationary (convexMixtureKernel α κ₁ κ₂) := by
  intro s
  change (ENNReal.ofReal α • κ₁ s + ENNReal.ofReal (1 - α) • κ₂ s) (M.admissible s) = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, h₁ s, h₂ s, mul_one]
  rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1)]
  simp

/-- Pointwise affinity of `policyOperatorBM` under convex kernel mixtures. -/
theorem policyOperatorBM_convexMixture {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (κ₁ κ₂ : Kernel S A) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (v : BoundedMeasurable S) :
    let _ := isMarkovKernel_convexMixtureKernel hα0 hα1 κ₁ κ₂
    M.policyOperatorBM (convexMixtureKernel α κ₁ κ₂) v =
      α • M.policyOperatorBM κ₁ v + (1 - α) • M.policyOperatorBM κ₂ v := by
  let _ := isMarkovKernel_convexMixtureKernel hα0 hα1 κ₁ κ₂
  ext s
  rw [policyOperatorBM_apply, BoundedMeasurable.add_apply, BoundedMeasurable.smul_apply,
    BoundedMeasurable.smul_apply, policyOperatorBM_apply, policyOperatorBM_apply]
  change ∫ a, M.actionValue v s a
    ∂(ENNReal.ofReal α • κ₁ s + ENNReal.ofReal (1 - α) • κ₂ s) = _
  rw [integral_add_measure
        ((M.integrable_actionValue_kernel κ₁ v s).smul_measure ENNReal.ofReal_ne_top)
        ((M.integrable_actionValue_kernel κ₂ v s).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]

/-- **Kuhn-type realization invariance for measurable/Polish randomized policies (`14.05`).**
For every admissible full-history randomized policy `π` and initial probability measure `μ`,
there exists an everywhere admissible stationary randomized Markov kernel `κ` with identical
discounted state-action occupation measure and identical discounted expected return
[bertsekas1978]. This differs from [bertsekas1978] by assuming compact Effros-measurable
admissible action fibers rather than analytic Borel constraints. -/
@[main_result, cite bertsekas1978 "Theorem 8.1" (relation := adapted)]
theorem randomized_history_realization_invariance [BorelSpace A] [PolishSpace A] [Nonempty A]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) :
    ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
      M.IsAdmissibleStationary κ ∧
      M.occupationMeasure (stationaryPolicy κ) μ = M.occupationMeasure π μ ∧
      M.discountedReturn (stationaryPolicy κ) μ = M.discountedReturn π μ :=
  M.stationary_realization_of_history_policy π μ hπ

/-- **Convexity of achievable discounted returns under randomized stationary policies (`14.05`).**
For any two admissible stationary randomized Markov kernels `κ₁, κ₂`, initial law `μ`,
and weight `α ∈ [0, 1]`, there exists an admissible stationary randomized Markov kernel `κ`
(obtained by disintegrating the convex mixture of occupation measures, not a pointwise kernel
mixture) whose expected discounted return equals `α V^{κ₁}(μ) + (1 - α) V^{κ₂}(μ)`
[puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.9.2" (relation := generalizes)]
theorem convex_achievable_discountedReturn [BorelSpace A] [PolishSpace A] [Nonempty A]
    (κ₁ κ₂ : Kernel S A) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (h₁ : M.IsAdmissibleStationary κ₁) (h₂ : M.IsAdmissibleStationary κ₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
      M.IsAdmissibleStationary κ ∧
      M.discountedReturn (stationaryPolicy κ) μ =
        α * M.discountedReturn (stationaryPolicy κ₁) μ +
          (1 - α) * M.discountedReturn (stationaryPolicy κ₂) μ := by
  have hflow₁ : M.IsDiscountedFlow μ (M.occupationMeasure (stationaryPolicy κ₁) μ) :=
    M.isDiscountedFlow_iff_exists_stationary_policy.mpr ⟨κ₁, inferInstance, h₁, rfl⟩
  have hflow₂ : M.IsDiscountedFlow μ (M.occupationMeasure (stationaryPolicy κ₂) μ) :=
    M.isDiscountedFlow_iff_exists_stationary_policy.mpr ⟨κ₂, inferInstance, h₂, rfl⟩
  have hαe : ENNReal.ofReal α ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hα1
  have h1sub : 1 - ENNReal.ofReal α = ENNReal.ofReal (1 - α) := by
    rw [ENNReal.ofReal_sub 1 hα0, ENNReal.ofReal_one]
  let νmix := ENNReal.ofReal α • M.occupationMeasure (stationaryPolicy κ₁) μ +
    ENNReal.ofReal (1 - α) • M.occupationMeasure (stationaryPolicy κ₂) μ
  have hflow_mix : M.IsDiscountedFlow μ νmix := by
    simpa only [νmix, h1sub] using M.isDiscountedFlow_convex hflow₁ hflow₂ hαe
  obtain ⟨κ, hκ, hκ_adm, hν⟩ := M.exists_stationary_of_isDiscountedFlow hflow_mix
  refine ⟨κ, hκ, hκ_adm, ?_⟩
  have hcost_int (ρ : Measure (S × A)) [IsFiniteMeasure ρ] :
      Integrable (Function.uncurry M.cost) ρ :=
    Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
      (Eventually.of_forall fun p ↦ by
        change ‖M.cost p.1 p.2‖ ≤ M.costBound
        rw [Real.norm_eq_abs]; exact M.abs_cost_le_costBound p.1 p.2)
  rw [M.discountedReturn_eq_integral_occupationMeasure (stationaryPolicy κ) μ, hν.1,
    M.discountedReturn_eq_integral_occupationMeasure (stationaryPolicy κ₁) μ,
    M.discountedReturn_eq_integral_occupationMeasure (stationaryPolicy κ₂) μ]
  change (1 - (M.discount : ℝ))⁻¹ * ∫ p, Function.uncurry M.cost p
      ∂(ENNReal.ofReal α • M.occupationMeasure (stationaryPolicy κ₁) μ +
        ENNReal.ofReal (1 - α) • M.occupationMeasure (stationaryPolicy κ₂) μ) = _
  rw [integral_add_measure ((hcost_int _).smul_measure ENNReal.ofReal_ne_top)
        ((hcost_int _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]
  dsimp only [Function.uncurry]
  ring

/-- **Sufficiency of a measurable deterministic policy over all randomized policies (`14.05`).**
Under Carathéodory cost and setwise-continuous transitions on an arbitrary measurable state space
`S` and Polish Borel action space `A`, there exists a measurable admissible deterministic policy
`f*` whose discounted return is at most that of every admissible randomized stationary Markov
kernel `κ` and every admissible randomized full-history policy `π` [bertsekas1978].
This differs from [bertsekas1978] by assuming Carathéodory cost and setwise-continuous kernels
on arbitrary measurable state spaces. -/
@[main_result, cite bertsekas1978 "Corollary 9.12.1" (relation := adapted)]
theorem optimal_deterministic_le_every_randomized [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ (κ : Kernel S A) [IsMarkovKernel κ] (μ : Measure S) [IsProbabilityMeasure μ],
        M.IsAdmissibleStationary κ →
        M.discountedReturn (deterministicPolicy f hf) μ ≤
          M.discountedReturn (stationaryPolicy κ) μ) ∧
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure S) [IsProbabilityMeasure μ],
        M.IsAdmissiblePolicy π →
        M.discountedReturn (deterministicPolicy f hf) μ ≤ M.discountedReturn π μ) := by
  obtain ⟨f, hf, hmem, _, _, hopt⟩ :=
    M.exists_optimal_stationary_policy_of_caratheodory hcost_cont hker
  refine ⟨f, hf, hmem, fun κ _ μ _ hκ ↦ hopt (stationaryPolicy κ) μ ?_, hopt⟩
  exact ⟨hκ, fun _ _ s ↦ hκ s⟩

end GeneralMDP

/-! ### Part 2: Distributional reward/cost and joint transition kernels (`14.04`) -/

/-- A general discounted MDP equipped with a **joint `(reward/cost, nextState)` probability
kernel** `jointTransition : Kernel (S × A) (ℝ × S)` generalizing scalar expected costs
(`[bellemare2017]`). -/
structure DistributionalMDP (S A : Type*) [MeasurableSpace S] [TopologicalSpace A]
    [MeasurableSpace A] extends ControlledMarkovProcess S A where
  /-- State-dependent admissible action set `Γ(s)`. -/
  admissible : S → Set A
  /-- Every state has at least one admissible action. -/
  nonempty_admissible : ∀ s, (admissible s).Nonempty
  /-- Every admissible action fiber is compact. -/
  isCompact_admissible : ∀ s, IsCompact (admissible s)
  /-- The admissible action correspondence is Effros measurable. -/
  isEffrosMeasurable_admissible : Correspondence.IsEffrosMeasurable admissible
  /-- Joint `(cost, nextState)` distribution kernel `P(dr, ds' | s, a)`. -/
  jointTransition : Kernel (S × A) (ℝ × S)
  /-- Markov property of the joint kernel. -/
  isMarkov_jointTransition : IsMarkovKernel jointTransition
  /-- Marginal consistency: the next-state marginal of `jointTransition` equals `transition`. -/
  jointTransition_snd : ∀ s a, (jointTransition (s, a)).snd = transition (s, a)
  /-- Uniform support bound `B` on the stage cost distribution. -/
  costSupportBound : ℝ
  /-- Nonnegativity of `costSupportBound`. -/
  costSupportBound_nonneg : 0 ≤ costSupportBound
  /-- Almost-sure boundedness of every realized stage cost. -/
  ae_abs_cost_le : ∀ s a, ∀ᵐ p ∂jointTransition (s, a), |p.1| ≤ costSupportBound
  /-- Discount factor `γ`. -/
  discount : NNReal
  /-- Strict discounting `γ < 1`. -/
  discount_lt_one : discount < 1

namespace DistributionalMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (D : DistributionalMDP S A)

instance : IsMarkovKernel D.jointTransition := D.isMarkov_jointTransition

/-- Marginal stage-cost distribution kernel `R(dr | s, a)` extracted from `D.jointTransition`. -/
noncomputable def costRewardKernel : Kernel (S × A) ℝ :=
  D.jointTransition.map Prod.fst

instance : IsMarkovKernel D.costRewardKernel := by
  dsimp only [costRewardKernel]
  exact Kernel.IsMarkovKernel.map D.jointTransition measurable_fst

/-- Mean stage cost `c(s, a) = ∫ r, r ∂R(dr | s, a)` recovered from the reward kernel. -/
noncomputable def meanCost (s : S) (a : A) : ℝ :=
  ∫ r, r ∂D.costRewardKernel (s, a)

theorem measurable_meanCost : Measurable (Function.uncurry D.meanCost) := by
  have hm : Measurable (fun q : (S × A) × ℝ ↦ q.2) := measurable_snd
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := D.costRewardKernel)).measurable

theorem meanCost_eq_integral_joint (s : S) (a : A) :
    D.meanCost s a = ∫ p, p.1 ∂D.jointTransition (s, a) := by
  rw [meanCost, costRewardKernel, Kernel.map_apply _ measurable_fst]
  change ∫ r, id r ∂Measure.map Prod.fst (D.jointTransition (s, a)) = _
  rw [integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable]
  rfl

theorem abs_meanCost_le (s : S) (a : A) : |D.meanCost s a| ≤ D.costSupportBound := by
  rw [D.meanCost_eq_integral_joint s a]
  have hint : Integrable (fun p : ℝ × S ↦ p.1) (D.jointTransition (s, a)) :=
    Integrable.of_bound measurable_fst.aestronglyMeasurable D.costSupportBound
      ((D.ae_abs_cost_le s a).mono fun p hp ↦ by simpa only [Real.norm_eq_abs] using hp)
  calc
    |∫ p, p.1 ∂D.jointTransition (s, a)|
        = ‖∫ p, p.1 ∂D.jointTransition (s, a)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ p, ‖p.1‖ ∂D.jointTransition (s, a) := norm_integral_le_integral_norm _
    _ ≤ ∫ _p, D.costSupportBound ∂D.jointTransition (s, a) :=
      integral_mono_ae hint.norm (integrable_const _)
        ((D.ae_abs_cost_le s a).mono fun p hp ↦ by simpa only [Real.norm_eq_abs] using hp)
    _ = D.costSupportBound := by simp

/-- **Exact mean-cost projection (`14.04`)**: recover a `GeneralMDP S A` whose scalar expected
cost equals the mean of the distributional cost kernel `D.costRewardKernel`. -/
noncomputable def toGeneralMDP : GeneralMDP S A where
  toControlledMarkovProcess := D.toControlledMarkovProcess
  admissible := D.admissible
  nonempty_admissible := D.nonempty_admissible
  isCompact_admissible := D.isCompact_admissible
  isEffrosMeasurable_admissible := D.isEffrosMeasurable_admissible
  cost := D.meanCost
  measurable_cost := D.measurable_meanCost
  bounded_cost := ⟨D.costSupportBound, D.abs_meanCost_le⟩
  discount := D.discount
  discount_lt_one := D.discount_lt_one

/-- Integrability of `(p.1 + γ * u p.2)` under `D.jointTransition (s, a)`. -/
theorem integrable_td_target (u : BoundedMeasurable S) (s : S) (a : A) :
    Integrable (fun p : ℝ × S ↦ p.1 + (D.discount : ℝ) * u p.2) (D.jointTransition (s, a)) :=
  Integrable.of_bound
    (measurable_fst.add ((u.measurable.comp measurable_snd).const_mul _)).aestronglyMeasurable
    (D.costSupportBound + (D.discount : ℝ) * ‖u‖)
    ((D.ae_abs_cost_le s a).mono fun p hp ↦ by
      rw [Real.norm_eq_abs]
      calc |p.1 + (D.discount : ℝ) * u p.2|
          ≤ |p.1| + (D.discount : ℝ) * |u p.2| := by
            have := abs_add_le p.1 ((D.discount : ℝ) * u p.2)
            rwa [abs_mul, abs_of_nonneg D.discount.coe_nonneg] at this
        _ ≤ D.costSupportBound + (D.discount : ℝ) * ‖u‖ :=
          add_le_add hp (mul_le_mul_of_nonneg_left (u.abs_apply_le_norm p.2) D.discount.coe_nonneg))

/-- **Second-moment Bellman operator (`14.04`)**:
`(S^κ w)(s) = E_{a ~ κ(s), (r, s') ~ P(s, a)}[r² + 2 γ r m^κ(s') + γ² w(s')]`,
whose unique fixed point is `E[(G^κ(s))²]` [bellemare2017]. -/
noncomputable def secondMomentOperator (κ : Kernel S A) [IsMarkovKernel κ]
    (w : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s :=
    let m := D.toGeneralMDP.policyValueBM κ
    ∫ a, (∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
      (D.discount : ℝ) ^ 2 * w p.2) ∂D.jointTransition (s, a)) ∂κ s
  measurable_toFun := by
    let m := D.toGeneralMDP.policyValueBM κ
    have hf : Measurable (fun p : ℝ × S ↦
        p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * w p.2) :=
      ((measurable_fst.pow_const 2).add
        ((measurable_const.mul measurable_fst).mul (m.measurable.comp measurable_snd))).add
        (measurable_const.mul (w.measurable.comp measurable_snd))
    have hinner : Measurable (fun q : S × A ↦
        ∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
          (D.discount : ℝ) ^ 2 * w p.2) ∂D.jointTransition q) :=
      (hf.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := D.jointTransition) |>.measurable
    exact (hinner.stronglyMeasurable.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).integral_kernel_prod_right'
        (κ := κ.comap Prod.fst measurable_fst) |>.measurable.comp
          ((measurable_id (α := S)).prodMk (measurable_id (α := S)))
  exists_bound := by
    let m := D.toGeneralMDP.policyValueBM κ
    let B := D.costSupportBound ^ 2 +
      2 * (D.discount : ℝ) * D.costSupportBound * ‖m‖ + (D.discount : ℝ) ^ 2 * ‖w‖
    have hpt_bd (s : S) (a : A) : ∀ᵐ p ∂D.jointTransition (s, a),
        |p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
          (D.discount : ℝ) ^ 2 * w p.2| ≤ B := by
      filter_upwards [D.ae_abs_cost_le s a] with p hp
      have hsq : |p.1 ^ 2| ≤ D.costSupportBound ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hp 2
      have h2γ_nn : 0 ≤ 2 * (D.discount : ℝ) :=
        mul_nonneg (by norm_num) D.discount.coe_nonneg
      have hcr : |2 * (D.discount : ℝ) * p.1 * m p.2| ≤
          2 * (D.discount : ℝ) * D.costSupportBound * ‖m‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg D.discount.coe_nonneg]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp h2γ_nn)
          (m.abs_apply_le_norm p.2) (abs_nonneg _)
          (mul_nonneg h2γ_nn D.costSupportBound_nonneg)
      have hw : |(D.discount : ℝ) ^ 2 * w p.2| ≤ (D.discount : ℝ) ^ 2 * ‖w‖ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (w.abs_apply_le_norm p.2) (sq_nonneg _)
      have htri1 := abs_add_le (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2)
        ((D.discount : ℝ) ^ 2 * w p.2)
      have htri2 := abs_add_le (p.1 ^ 2) (2 * (D.discount : ℝ) * p.1 * m p.2)
      linarith
    refine ⟨B, fun s ↦ ?_⟩
    have hf : Measurable (fun p : ℝ × S ↦
        p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * w p.2) :=
      ((measurable_fst.pow_const 2).add
        ((measurable_const.mul measurable_fst).mul (m.measurable.comp measurable_snd))).add
        (measurable_const.mul (w.measurable.comp measurable_snd))
    have hinner_m : Measurable (fun a : A ↦
        ∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
          (D.discount : ℝ) ^ 2 * w p.2) ∂D.jointTransition (s, a)) :=
      (hf.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := D.jointTransition) |>.measurable.comp (measurable_const.prodMk measurable_id)
    have hinner_bd (a : A) :
        |∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
          (D.discount : ℝ) ^ 2 * w p.2) ∂D.jointTransition (s, a)| ≤ B := by
      have hint : Integrable (fun p : ℝ × S ↦
          p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * w p.2)
          (D.jointTransition (s, a)) :=
        Integrable.of_bound hf.aestronglyMeasurable B
          ((hpt_bd s a).mono fun p hp ↦ by simpa only [Real.norm_eq_abs] using hp)
      calc _ = ‖∫ p, _ ∂D.jointTransition (s, a)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖_‖ ∂D.jointTransition (s, a) := norm_integral_le_integral_norm _
        _ ≤ ∫ _p, B ∂D.jointTransition (s, a) :=
          integral_mono_ae hint.norm (integrable_const _)
            ((hpt_bd s a).mono fun p hp ↦ by simpa only [Real.norm_eq_abs] using hp)
        _ = B := by simp
    have houter_int : Integrable (fun a : A ↦
        ∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
          (D.discount : ℝ) ^ 2 * w p.2) ∂D.jointTransition (s, a)) (κ s) :=
      Integrable.of_bound hinner_m.aestronglyMeasurable B
        (Eventually.of_forall fun a ↦ by simpa only [Real.norm_eq_abs] using hinner_bd a)
    calc |∫ a, _ ∂κ s| = ‖∫ a, _ ∂κ s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖_‖ ∂κ s := norm_integral_le_integral_norm _
      _ ≤ ∫ _a, B ∂κ s := integral_mono houter_int.norm (integrable_const _)
          (fun a ↦ by simpa only [Real.norm_eq_abs] using hinner_bd a)
      _ = B := by simp

/-- **Distributional second-moment Bellman contraction (`14.04`)**:
`D.secondMomentOperator κ` is a `γ²`-contraction on `BoundedMeasurable S` [bellemare2017].
This differs from [bellemare2017] by proving contraction of the second-moment Bellman operator
directly in `BoundedMeasurable S` rather than Wasserstein distance on distributions. -/
@[main_result, cite bellemare2017 "Lemma 3" (relation := adapted)]
theorem secondMomentOperator_contracting (κ : Kernel S A) [IsMarkovKernel κ] :
    ContractingWith (D.discount ^ 2) (D.secondMomentOperator κ) := by
  refine ⟨by
    change (D.discount : ℝ) ^ 2 < 1
    have hlt : (D.discount : ℝ) < 1 := D.discount_lt_one
    nlinarith [D.discount.coe_nonneg],
    LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [BoundedMeasurable.dist_le_iff (mul_nonneg (by exact_mod_cast sq_nonneg (D.discount : ℝ))
    dist_nonneg)]
  intro s
  let m := D.toGeneralMDP.policyValueBM κ
  have hmk_int (w : BoundedMeasurable S) (a : A) :
      Integrable (fun p : ℝ × S ↦
        p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * w p.2)
        (D.jointTransition (s, a)) := by
    have hf : Measurable (fun p : ℝ × S ↦
        p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * w p.2) :=
      ((measurable_fst.pow_const 2).add
        ((measurable_const.mul measurable_fst).mul (m.measurable.comp measurable_snd))).add
        (measurable_const.mul (w.measurable.comp measurable_snd))
    let B := D.costSupportBound ^ 2 +
      2 * (D.discount : ℝ) * D.costSupportBound * ‖m‖ + (D.discount : ℝ) ^ 2 * ‖w‖
    refine Integrable.of_bound hf.aestronglyMeasurable B ?_
    filter_upwards [D.ae_abs_cost_le s a] with p hp
    rw [Real.norm_eq_abs]
    have hsq : |p.1 ^ 2| ≤ D.costSupportBound ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    have h2γ_nn : 0 ≤ 2 * (D.discount : ℝ) :=
      mul_nonneg (by norm_num) D.discount.coe_nonneg
    have hcr : |2 * (D.discount : ℝ) * p.1 * m p.2| ≤
        2 * (D.discount : ℝ) * D.costSupportBound * ‖m‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg D.discount.coe_nonneg]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp h2γ_nn)
        (m.abs_apply_le_norm p.2) (abs_nonneg _)
        (mul_nonneg h2γ_nn D.costSupportBound_nonneg)
    have hw : |(D.discount : ℝ) ^ 2 * w p.2| ≤ (D.discount : ℝ) ^ 2 * ‖w‖ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (w.abs_apply_le_norm p.2) (sq_nonneg _)
    linarith [abs_add_le (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2)
      ((D.discount : ℝ) ^ 2 * w p.2),
      abs_add_le (p.1 ^ 2) (2 * (D.discount : ℝ) * p.1 * m p.2)]
  have houter_int (w : BoundedMeasurable S) :
      Integrable (fun a : A ↦
        ∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
          (D.discount : ℝ) ^ 2 * w p.2) ∂D.jointTransition (s, a)) (κ s) := by
    have hf : Measurable (fun p : ℝ × S ↦
        p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * w p.2) :=
      ((measurable_fst.pow_const 2).add
        ((measurable_const.mul measurable_fst).mul (m.measurable.comp measurable_snd))).add
        (measurable_const.mul (w.measurable.comp measurable_snd))
    have hm : Measurable (fun a : A ↦
        ∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
          (D.discount : ℝ) ^ 2 * w p.2) ∂D.jointTransition (s, a)) :=
      (hf.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := D.jointTransition) |>.measurable.comp (measurable_const.prodMk measurable_id)
    let B := D.costSupportBound ^ 2 +
      2 * (D.discount : ℝ) * D.costSupportBound * ‖m‖ + (D.discount : ℝ) ^ 2 * ‖w‖
    refine Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun a ↦ ?_)
    have hpt : ∀ᵐ p ∂D.jointTransition (s, a),
        |p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 +
          (D.discount : ℝ) ^ 2 * w p.2| ≤ B := by
      filter_upwards [D.ae_abs_cost_le s a] with p hp
      have hsq : |p.1 ^ 2| ≤ D.costSupportBound ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
      have h2γ_nn : 0 ≤ 2 * (D.discount : ℝ) :=
        mul_nonneg (by norm_num) D.discount.coe_nonneg
      have hcr : |2 * (D.discount : ℝ) * p.1 * m p.2| ≤
          2 * (D.discount : ℝ) * D.costSupportBound * ‖m‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg D.discount.coe_nonneg]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp h2γ_nn)
          (m.abs_apply_le_norm p.2) (abs_nonneg _)
          (mul_nonneg h2γ_nn D.costSupportBound_nonneg)
      have hw : |(D.discount : ℝ) ^ 2 * w p.2| ≤ (D.discount : ℝ) ^ 2 * ‖w‖ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (w.abs_apply_le_norm p.2) (sq_nonneg _)
      linarith [abs_add_le (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2)
        ((D.discount : ℝ) ^ 2 * w p.2),
        abs_add_le (p.1 ^ 2) (2 * (D.discount : ℝ) * p.1 * m p.2)]
    calc ‖∫ p, _ ∂D.jointTransition (s, a)‖
        ≤ ∫ p, ‖_‖ ∂D.jointTransition (s, a) := norm_integral_le_integral_norm _
      _ ≤ ∫ _p, B ∂D.jointTransition (s, a) :=
        integral_mono_ae (hmk_int w a).norm (integrable_const _)
          (hpt.mono fun p hp ↦ by simpa only [Real.norm_eq_abs] using hp)
      _ = B := by simp
  have hinner_diff (a : A) :
      |∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * u p.2)
          ∂D.jointTransition (s, a) -
        ∫ p, (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * v p.2)
          ∂D.jointTransition (s, a)| ≤ (D.discount : ℝ) ^ 2 * dist u v := by
    rw [← integral_sub (hmk_int u a) (hmk_int v a)]
    have hsimp : (fun p : ℝ × S ↦
        (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * u p.2) -
        (p.1 ^ 2 + 2 * (D.discount : ℝ) * p.1 * m p.2 + (D.discount : ℝ) ^ 2 * v p.2)) =
        fun p : ℝ × S ↦ (D.discount : ℝ) ^ 2 * (u - v) p.2 := by
      funext p; rw [BoundedMeasurable.sub_apply]; ring
    rw [hsimp, integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg _), dist_eq_norm]
    have hbd : |∫ p : ℝ × S, (u - v) p.2 ∂D.jointTransition (s, a)| ≤ ‖u - v‖ := by
      have hi : Integrable (fun p : ℝ × S ↦ (u - v) p.2) (D.jointTransition (s, a)) :=
        Integrable.of_bound ((u - v).measurable.comp measurable_snd).aestronglyMeasurable
          ‖u - v‖
          (Eventually.of_forall fun p ↦ by
            simpa only [Real.norm_eq_abs] using (u - v).abs_apply_le_norm p.2)
      calc _ = ‖∫ p, (u - v) p.2 ∂D.jointTransition (s, a)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖(u - v) p.2‖ ∂D.jointTransition (s, a) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _p, ‖u - v‖ ∂D.jointTransition (s, a) :=
          integral_mono hi.norm (integrable_const _)
            (fun p ↦ by simpa only [Real.norm_eq_abs] using (u - v).abs_apply_le_norm p.2)
        _ = ‖u - v‖ := by simp
    exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
  change |∫ a, _ ∂κ s - ∫ a, _ ∂κ s| ≤ _
  rw [← integral_sub (houter_int u) (houter_int v)]
  calc |∫ a, _ ∂κ s| = ‖∫ a, _ ∂κ s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖_‖ ∂κ s := norm_integral_le_integral_norm _
    _ ≤ ∫ _a, (D.discount : ℝ) ^ 2 * dist u v ∂κ s :=
      integral_mono ((houter_int u).sub (houter_int v)).norm (integrable_const _)
        (fun a ↦ by
          dsimp only [Pi.sub_apply]
          rw [Real.norm_eq_abs]
          exact hinner_diff a)
    _ = ((D.discount ^ 2 : ℝ≥0) : ℝ) * dist u v := by simp [NNReal.coe_pow]

/-- Exact pushforward distributional Bellman update `T^κ_dist Z` for a return-distribution
kernel `Z : Kernel S ℝ` [bellemare2017]. -/
noncomputable def distributionalBellmanKernel (κ : Kernel S A)
    (Z : Kernel S ℝ) (s : S) : Measure ℝ :=
  (D.jointTransition ∘ₘ ((Measure.dirac s).prod (κ s))).bind
    (fun p : ℝ × S ↦ (Z p.2).map (fun z ↦ p.1 + (D.discount : ℝ) * z))

/-- **Mean-projection equivariance of the distributional Bellman operator (`14.04`)**:
for any stationary Markov policy `κ` and uniformly bounded return-distribution kernel `Z`,
the mean of `T^κ_dist Z s` equals the classical Bellman expectation operator applied to the
mean function `s' ↦ ∫ z, z ∂Z s'` [bellemare2017]. This differs from [bellemare2017] by
working with uniformly bounded reward distributions over arbitrary measurable spaces. -/
@[main_result, cite bellemare2017 "Section 4, distributional Bellman operator"
  (relation := adapted)]
theorem distributionalBellman_mean_eq (κ : Kernel S A) [IsMarkovKernel κ]
    (Z : Kernel S ℝ) [IsMarkovKernel Z] {B : ℝ}
    (hZ_bd : ∀ s, ∀ᵐ z ∂Z s, |z| ≤ B) (s : S) :
    ∫ r, r ∂D.distributionalBellmanKernel κ Z s =
      D.toGeneralMDP.policyOperatorBM κ
        ⟨fun s' ↦ ∫ z, z ∂Z s',
          ((measurable_id (α := ℝ)).stronglyMeasurable.comp_measurable
            (measurable_snd (α := S))).integral_kernel_prod_right' (κ := Z) |>.measurable,
          ⟨B, fun s' ↦ by
            have hi : Integrable (id : ℝ → ℝ) (Z s') :=
              Integrable.of_bound measurable_id.aestronglyMeasurable B
                ((hZ_bd s').mono fun z hz ↦ by
                  simpa only [id_eq, Real.norm_eq_abs] using hz)
            calc |∫ z, z ∂Z s'| = ‖∫ z, z ∂Z s'‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ z, ‖z‖ ∂Z s' := norm_integral_le_integral_norm _
              _ ≤ ∫ _z, B ∂Z s' := integral_mono_ae hi.norm (integrable_const _)
                ((hZ_bd s').mono fun z hz ↦ by simpa only [Real.norm_eq_abs] using hz)
              _ = B := by simp⟩⟩ s := by
  let uBM : BoundedMeasurable S :=
    ⟨fun s' ↦ ∫ z, z ∂Z s',
      ((measurable_id (α := ℝ)).stronglyMeasurable.comp_measurable
        (measurable_snd (α := S))).integral_kernel_prod_right' (κ := Z) |>.measurable,
      ⟨B, fun s' ↦ by
        have hi : Integrable (id : ℝ → ℝ) (Z s') :=
          Integrable.of_bound measurable_id.aestronglyMeasurable B
            ((hZ_bd s').mono fun z hz ↦ by
              simpa only [id_eq, Real.norm_eq_abs] using hz)
        calc |∫ z, z ∂Z s'| = ‖∫ z, z ∂Z s'‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z, ‖z‖ ∂Z s' := norm_integral_le_integral_norm _
          _ ≤ ∫ _z, B ∂Z s' := integral_mono_ae hi.norm (integrable_const _)
            ((hZ_bd s').mono fun z hz ↦ by simpa only [Real.norm_eq_abs] using hz)
          _ = B := by simp⟩⟩
  let Kpush : Kernel (ℝ × S) ℝ :=
    { toFun := fun p : ℝ × S ↦ (Z p.2).map (fun z ↦ p.1 + (D.discount : ℝ) * z)
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
        have hpre : Measurable (fun q : (ℝ × S) × ℝ ↦ q.1.1 + (D.discount : ℝ) * q.2) :=
          (measurable_fst.comp measurable_fst).add (measurable_const.mul measurable_snd)
        have hset : MeasurableSet
            {q : (ℝ × S) × ℝ | q.1.1 + (D.discount : ℝ) * q.2 ∈ E} := hpre hE
        have hZ_m : Measurable (fun p : ℝ × S ↦
            Z p.2 {z : ℝ | p.1 + (D.discount : ℝ) * z ∈ E}) :=
          Kernel.measurable_kernel_prodMk_left (κ := Z.comap (Prod.snd : ℝ × S → S)
            measurable_snd) hset
        convert hZ_m using 1
        funext p
        have hfp : Measurable (fun z : ℝ ↦ p.1 + (D.discount : ℝ) * z) :=
          measurable_const.add (measurable_const.mul measurable_id)
        rw [Measure.map_apply hfp hE]
        rfl }
  have hfp (p : ℝ × S) : Measurable (fun z : ℝ ↦ p.1 + (D.discount : ℝ) * z) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hKpush_mk : IsMarkovKernel Kpush := ⟨fun p ↦ ⟨by
    change ((Z p.2).map (fun z ↦ p.1 + (D.discount : ℝ) * z)) Set.univ = 1
    rw [Measure.map_apply (hfp p) MeasurableSet.univ]
    simp⟩⟩
  let ρ : Measure (ℝ × S) := D.jointTransition ∘ₘ ((Measure.dirac s).prod (κ s))
  have hdist_eq : D.distributionalBellmanKernel κ Z s = Kpush ∘ₘ ρ := rfl
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    dsimp only [ρ]
    rw [Measure.bind_apply MeasurableSet.univ D.jointTransition.aemeasurable]
    simp⟩
  have hmean_push (p : ℝ × S) :
      ∫ r, r ∂Kpush p = p.1 + (D.discount : ℝ) * uBM p.2 := by
    change ∫ r, id r ∂((Z p.2).map (fun z ↦ p.1 + (D.discount : ℝ) * z)) = _
    rw [integral_map (hfp p).aemeasurable measurable_id.aestronglyMeasurable]
    dsimp only [id_eq]
    have hi : Integrable (fun z : ℝ ↦ z) (Z p.2) :=
      Integrable.of_bound measurable_id.aestronglyMeasurable B
        ((hZ_bd p.2).mono fun z hz ↦ by simpa only [Real.norm_eq_abs] using hz)
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul]
    simp [uBM]
  have hae_ρ : ∀ᵐ p ∂ρ, |p.1| ≤ D.costSupportBound := by
    rw [ae_iff]
    have hm : MeasurableSet {p : ℝ × S | ¬ |p.1| ≤ D.costSupportBound} :=
      (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).compl
    change (D.jointTransition ∘ₘ ((Measure.dirac s).prod (κ s))) _ = 0
    rw [Measure.bind_apply hm D.jointTransition.aemeasurable]
    have hzero (q : S × A) :
        D.jointTransition q {p : ℝ × S | ¬ |p.1| ≤ D.costSupportBound} = 0 :=
      (ae_iff.mp (D.ae_abs_cost_le q.1 q.2))
    simp_rw [hzero]
    simp
  have hint_id : Integrable (fun r : ℝ ↦ r) (Kpush ∘ₘ ρ) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    change ∫⁻ r, ‖r‖ₑ ∂(Kpush ∘ₘ ρ) < ∞
    rw [Measure.lintegral_bind (f := fun r : ℝ ↦ ‖r‖ₑ) Kpush.aemeasurable
      measurable_id.enorm.aemeasurable]
    have hbd_ae : ∀ᵐ p ∂ρ,
        ∫⁻ r, ‖r‖ₑ ∂Kpush p ≤
          ENNReal.ofReal (D.costSupportBound + (D.discount : ℝ) * B) := by
      filter_upwards [hae_ρ] with p hp
      change ∫⁻ r, ‖r‖ₑ ∂((Z p.2).map (fun z ↦ p.1 + (D.discount : ℝ) * z)) ≤ _
      rw [lintegral_map (f := fun r : ℝ ↦ ‖r‖ₑ) measurable_id.enorm (hfp p)]
      calc ∫⁻ z, ‖p.1 + (D.discount : ℝ) * z‖ₑ ∂Z p.2
          ≤ ∫⁻ _z, ENNReal.ofReal (D.costSupportBound + (D.discount : ℝ) * B) ∂Z p.2 := by
            refine lintegral_mono_ae ((hZ_bd p.2).mono fun z hz ↦ ?_)
            rw [Real.enorm_eq_ofReal_abs]
            apply ENNReal.ofReal_le_ofReal
            have h1 := abs_add_le p.1 ((D.discount : ℝ) * z)
            rw [abs_mul, abs_of_nonneg D.discount.coe_nonneg] at h1
            linarith [mul_le_mul_of_nonneg_left hz D.discount.coe_nonneg]
        _ = ENNReal.ofReal (D.costSupportBound + (D.discount : ℝ) * B) := by simp
    calc ∫⁻ p, (∫⁻ r, ‖r‖ₑ ∂Kpush p) ∂ρ
        ≤ ∫⁻ _p, ENNReal.ofReal (D.costSupportBound + (D.discount : ℝ) * B) ∂ρ :=
          lintegral_mono_ae hbd_ae
      _ = ENNReal.ofReal (D.costSupportBound + (D.discount : ℝ) * B) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  rw [hdist_eq, GeneralMDP.integral_bind_kernel Kpush ρ hint_id]
  simp_rw [hmean_push]
  have hint_joint (a : A) :
      Integrable (fun p : ℝ × S ↦ p.1 + (D.discount : ℝ) * uBM p.2)
        (D.jointTransition (s, a)) :=
    D.integrable_td_target uBM s a
  have hρ_int : Integrable (fun p : ℝ × S ↦ p.1 + (D.discount : ℝ) * uBM p.2) ρ :=
    Integrable.of_bound
      (measurable_fst.add ((uBM.measurable.comp measurable_snd).const_mul _)).aestronglyMeasurable
      (D.costSupportBound + (D.discount : ℝ) * ‖uBM‖)
      (hae_ρ.mono fun p hp ↦ by
        rw [Real.norm_eq_abs]
        have h1 := abs_add_le p.1 ((D.discount : ℝ) * uBM p.2)
        rw [abs_mul, abs_of_nonneg D.discount.coe_nonneg] at h1
        linarith [mul_le_mul_of_nonneg_left (uBM.abs_apply_le_norm p.2) D.discount.coe_nonneg])
  have hbind_ρ := GeneralMDP.integral_bind_kernel D.jointTransition
    ((Measure.dirac s).prod (κ s)) hρ_int
  change ∫ p, (p.1 + (D.discount : ℝ) * uBM p.2) ∂ρ = _
  rw [hbind_ρ]
  have hprod_int : Integrable (fun q : S × A ↦
      ∫ p, (p.1 + (D.discount : ℝ) * uBM p.2) ∂D.jointTransition q)
      ((Measure.dirac s).prod (κ s)) := by
    have htd_m : Measurable (fun p : ℝ × S ↦ p.1 + (D.discount : ℝ) * uBM p.2) :=
      measurable_fst.add ((uBM.measurable.comp measurable_snd).const_mul _)
    have hm : Measurable (fun q : S × A ↦
        ∫ p, (p.1 + (D.discount : ℝ) * uBM p.2) ∂D.jointTransition q) :=
      (htd_m.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := D.jointTransition) |>.measurable
    refine Integrable.of_bound hm.aestronglyMeasurable
      (D.costSupportBound + (D.discount : ℝ) * ‖uBM‖) (Eventually.of_forall fun q ↦ ?_)
    calc ‖∫ p, _ ∂D.jointTransition q‖
        ≤ ∫ p, ‖_‖ ∂D.jointTransition q := norm_integral_le_integral_norm _
      _ ≤ ∫ _p, (D.costSupportBound + (D.discount : ℝ) * ‖uBM‖) ∂D.jointTransition q :=
        integral_mono_ae (D.integrable_td_target uBM q.1 q.2).norm (integrable_const _)
          ((D.ae_abs_cost_le q.1 q.2).mono fun p hp ↦ by
            dsimp only
            rw [Real.norm_eq_abs]
            have h1 := abs_add_le p.1 ((D.discount : ℝ) * uBM p.2)
            rw [abs_mul, abs_of_nonneg D.discount.coe_nonneg] at h1
            linarith [mul_le_mul_of_nonneg_left (uBM.abs_apply_le_norm p.2) D.discount.coe_nonneg])
      _ = D.costSupportBound + (D.discount : ℝ) * ‖uBM‖ := by simp
  have hprod_eq : (Measure.dirac s).prod (κ s) = Measure.dirac s ⊗ₘ Kernel.const S (κ s) := by
    rw [Measure.compProd_const]
  rw [hprod_eq] at hprod_int ⊢
  rw [Measure.integral_compProd hprod_int]
  have htd_m : Measurable (fun p : ℝ × S ↦ p.1 + (D.discount : ℝ) * uBM p.2) :=
    measurable_fst.add ((uBM.measurable.comp measurable_snd).const_mul _)
  have hinner_m : Measurable (fun q : S × A ↦
      ∫ p, (p.1 + (D.discount : ℝ) * uBM p.2) ∂D.jointTransition q) :=
    (htd_m.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := D.jointTransition) |>.measurable
  have hm_a : Measurable (fun s' : S ↦ ∫ a, (∫ p, (p.1 + (D.discount : ℝ) * uBM p.2)
      ∂D.jointTransition (s', a)) ∂κ s) :=
    (hinner_m.stronglyMeasurable.integral_kernel_prod_right'
      (κ := Kernel.const S (κ s))).measurable
  change ∫ s', (∫ a, (∫ p, (p.1 + (D.discount : ℝ) * uBM p.2)
    ∂D.jointTransition (s', a)) ∂κ s) ∂Measure.dirac s = _
  rw [integral_dirac' _ s hm_a.stronglyMeasurable, GeneralMDP.policyOperatorBM_apply]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  have hi1 : Integrable (fun p : ℝ × S ↦ p.1) (D.jointTransition (s, a)) :=
    Integrable.of_bound measurable_fst.aestronglyMeasurable D.costSupportBound
      ((D.ae_abs_cost_le s a).mono fun p hp ↦ by simpa only [Real.norm_eq_abs] using hp)
  have hi2 : Integrable (fun p : ℝ × S ↦ uBM p.2) (D.jointTransition (s, a)) :=
    Integrable.of_bound (uBM.measurable.comp measurable_snd).aestronglyMeasurable ‖uBM‖
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using uBM.abs_apply_le_norm p.2)
  dsimp only
  rw [integral_add hi1 (hi2.const_mul _), integral_const_mul]
  change _ = D.meanCost s a + (D.discount : ℝ) * ∫ s', uBM s' ∂D.transition (s, a)
  rw [D.meanCost_eq_integral_joint s a, ← D.jointTransition_snd s a, Measure.snd,
    integral_map measurable_snd.aemeasurable uBM.stronglyMeasurable.aestronglyMeasurable]

end DistributionalMDP

end OptimizationDynamics
