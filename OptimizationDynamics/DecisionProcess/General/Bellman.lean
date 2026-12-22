/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import OptimizationDynamics.Foundations.Topology.Order.Berge
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance

/-!
# Bellman contraction and optimal stationary policy existence for general discounted MDPs

This module proves Bellman contraction, uniqueness of the bounded optimal value function,
existence of a measurable deterministic optimal stationary policy via measurable Berge selection
(Castaing representations and Kuratowski–Ryll-Nardzewski), and optimality against **all**
admissible full-history randomized policies under two standard general regularity regimes:

1. **Carathéodory / setwise-continuous regime (Schäl 1975 / Blackwell 1965):**
   On an arbitrary measurable state space `S` (no topology required) and a Polish Borel action
   space `A`, with compact nonempty Effros-measurable admissible sets `admissible s`, Carathéodory
   cost `c` (measurable in `s` for each `a`, continuous in `a` for each `s`), and a transition
   kernel whose expectation of every bounded measurable function is continuous in `a` for each `s`.
   The Bellman optimality operator contracts the Banach space `BoundedMeasurable S`.

2. **Weakly continuous / Feller regime (Maitra 1968 / Berge 1963):**
   On a topological state space `S` with measurable open sets and a Polish Borel action space `A`,
   with upper and lower hemicontinuous compact nonempty admissible correspondence `admissible`,
   jointly continuous bounded cost `c`, and a weakly continuous (Feller) transition kernel mapping
   `S →ᵇ ℝ` into continuous functions on `S × A`. The Bellman optimality operator contracts the
   Banach space `S →ᵇ ℝ`, and `MeasurableBerge` extracts a measurable deterministic optimal
   stationary selector.

In both regimes, the constructed deterministic stationary policy attains the unique Bellman value
for every initial probability measure `μ` and beats every admissible full-history randomized
policy simultaneously.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Pointwise one-step action value (Q-function) for a real-valued continuation function `v`. -/
noncomputable def actionValue (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.cost s a + M.discount * ∫ s', v s' ∂M.transition (s, a)

/-- Pointwise Bellman optimality operator, minimizing the action value over `M.admissible s`. -/
noncomputable def bellmanFun (v : S → ℝ) (s : S) : ℝ :=
  ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.actionValue v)) s

/-- Action-value expectation of a bounded measurable function is bounded by
`M.costBound + M.discount * ‖v‖`. -/
theorem abs_actionValue_le (v : BoundedMeasurable S) (s : S) (a : A) :
    |M.actionValue v s a| ≤ M.costBound + M.discount * ‖v‖ := by
  calc
    |M.actionValue v s a| ≤ |M.cost s a| + |M.discount * ∫ s', v s' ∂M.transition (s, a)| :=
      abs_add_le _ _
    _ = |M.cost s a| + M.discount * |∫ s', v s' ∂M.transition (s, a)| := by
      rw [abs_mul, abs_of_nonneg M.discount_nonneg]
    _ ≤ M.costBound + M.discount * ‖v‖ :=
      add_le_add (M.abs_cost_le_costBound s a)
        (mul_le_mul_of_nonneg_left (v.abs_integral_le_norm (M.transition (s, a)))
          M.discount_nonneg)

/-- Uniform Lipschitz bound on the action value in the supremum norm of bounded measurable
continuation functions. -/
theorem abs_actionValue_sub_le (v w : BoundedMeasurable S) (s : S) (a : A) :
    |M.actionValue v s a - M.actionValue w s a| ≤ M.discount * ‖v - w‖ := by
  have hdiff : M.actionValue v s a - M.actionValue w s a =
      M.discount * ∫ s', (v - w) s' ∂M.transition (s, a) := by
    simp only [actionValue]
    rw [show (fun s' ↦ (v - w) s') = (fun s' ↦ v s' - w s') from rfl,
      integral_sub (v.integrable _) (w.integrable _)]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
  exact mul_le_mul_of_nonneg_left ((v - w).abs_integral_le_norm (M.transition (s, a)))
    M.discount_nonneg

/-- Uniform Lipschitz bound on the action value in the supremum norm of bounded continuous
continuation functions. -/
theorem abs_actionValue_sub_le_bcf [TopologicalSpace S] [OpensMeasurableSpace S]
    (v w : S →ᵇ ℝ) (s : S) (a : A) :
    |M.actionValue v s a - M.actionValue w s a| ≤ M.discount * ‖v - w‖ := by
  have hint (u : S →ᵇ ℝ) (p : S × A) : Integrable (u : S → ℝ) (M.transition p) :=
    (BoundedMeasurable.ofBoundedContinuous u).integrable (M.transition p)
  have hdiff : M.actionValue v s a - M.actionValue w s a =
      M.discount * ∫ s', (v - w) s' ∂M.transition (s, a) := by
    simp only [actionValue]
    rw [show (fun s' ↦ (v - w) s') = (fun s' ↦ v s' - w s') from rfl,
      integral_sub (hint v _) (hint w _)]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
  calc
    |∫ s', (v - w) s' ∂M.transition (s, a)|
        = ‖∫ s', (v - w) s' ∂M.transition (s, a)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s', ‖(v - w) s'‖ ∂M.transition (s, a) := norm_integral_le_integral_norm _
    _ ≤ ∫ _s', ‖v - w‖ ∂M.transition (s, a) :=
      integral_mono (hint (v - w) _).norm (integrable_const _) fun s' ↦
        BoundedContinuousFunction.norm_coe_le_norm (v - w) s'
    _ = ‖v - w‖ := by simp

theorem actionValue_measurable_left (v : BoundedMeasurable S) (a : A) :
    Measurable (fun s ↦ M.actionValue v s a) := by
  have hcost : Measurable (fun s ↦ M.cost s a) :=
    M.measurable_cost.comp (measurable_id.prodMk measurable_const)
  have hint : Measurable (fun s ↦ ∫ s', v s' ∂M.transition (s, a)) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp (measurable_id.prodMk measurable_const)
  exact hcost.add (hint.const_mul _)

/-- Pointwise contraction estimate for `M.bellmanFun` whenever the fiber infima are attained. -/
theorem abs_bellmanFun_sub_le_of_bdd {v w : S → ℝ} {s : S} {R : ℝ}
    (hcv : ContinuousOn (fun a ↦ M.actionValue v s a) (M.admissible s))
    (hcw : ContinuousOn (fun a ↦ M.actionValue w s a) (M.admissible s))
    (hbd : ∀ a ∈ M.admissible s, |M.actionValue v s a - M.actionValue w s a| ≤ R) :
    |M.bellmanFun v s - M.bellmanFun w s| ≤ R := by
  have hv_bdd : BddBelow ((fun a ↦ M.actionValue v s a) '' M.admissible s) :=
    ((M.isCompact_admissible s).image_of_continuousOn hcv).bddBelow
  have hw_bdd : BddBelow ((fun a ↦ M.actionValue w s a) '' M.admissible s) :=
    ((M.isCompact_admissible s).image_of_continuousOn hcw).bddBelow
  obtain ⟨av, hav, hvalv⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcv
  obtain ⟨aw, haw, hvalw⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcw
  have hmv : M.bellmanFun v s = M.actionValue v s av :=
    (show IsLeast ((fun a ↦ M.actionValue v s a) '' M.admissible s) (M.actionValue v s av) from
      ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalv hb⟩).csInf_eq
  have hmw : M.bellmanFun w s = M.actionValue w s aw :=
    (show IsLeast ((fun a ↦ M.actionValue w s a) '' M.admissible s) (M.actionValue w s aw) from
      ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalw hb⟩).csInf_eq
  have hlev (a : A) (ha : a ∈ M.admissible s) : M.bellmanFun v s ≤ M.actionValue v s a :=
    csInf_le hv_bdd ⟨a, ha, rfl⟩
  have hlew (a : A) (ha : a ∈ M.admissible s) : M.bellmanFun w s ≤ M.actionValue w s a :=
    csInf_le hw_bdd ⟨a, ha, rfl⟩
  rw [abs_sub_le_iff]
  constructor
  · have h := (abs_sub_le_iff.mp (hbd aw haw)).1
    linarith [hlev aw haw, hmw]
  · have h := (abs_sub_le_iff.mp (hbd av hav)).2
    linarith [hlew av hav, hmv]

/-! ### Regime 1: Carathéodory cost and setwise-continuous kernel (Schäl 1975 / Blackwell 1965) -/

/-- A transition kernel is setwise continuous in the action variable if integrating any bounded
measurable state function against `M.transition (s, a)` depends continuously on `a` for each `s`. -/
def SetwiseContinuousInAction : Prop :=
  ∀ (v : BoundedMeasurable S) (s : S), Continuous (fun a ↦ ∫ s', v s' ∂M.transition (s, a))

section Caratheodory

variable [BorelSpace A] [PolishSpace A]

omit [BorelSpace A] [PolishSpace A] in
/-- The action value is continuous in `a` under Carathéodory cost and setwise continuity in `a`. -/
theorem continuous_actionValue_right (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) (s : S) :
    Continuous (M.actionValue v s) :=
  (hcost_cont s).add ((hker v s).const_mul _)

/-- The Bellman optimality operator on `BoundedMeasurable S` in the Carathéodory /
setwise-continuous regime, constructed via measurable Berge (`measurable_minimumValue`). -/
noncomputable def bellmanOperatorBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun := M.bellmanFun v
  measurable_toFun := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable A
    exact ParametricOptimization.measurable_minimumValue M.isCompact_admissible
      M.nonempty_admissible M.isEffrosMeasurable_admissible (M.actionValue_measurable_left v)
      (M.continuous_actionValue_right hcost_cont hker v)
  exists_bound := by
    refine ⟨M.costBound + M.discount * ‖v‖, fun s ↦ ?_⟩
    have hc : ContinuousOn (fun a ↦ M.actionValue v s a) (M.admissible s) :=
      (M.continuous_actionValue_right hcost_cont hker v s).continuousOn
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · refine le_csInf ((M.nonempty_admissible s).image _) ?_
      rintro _ ⟨b, _, rfl⟩
      exact (abs_le.mp (M.abs_actionValue_le v s b)).1
    · obtain ⟨b, hb⟩ := M.nonempty_admissible s
      exact (csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc).bddBelow
        ⟨b, hb, rfl⟩).trans (abs_le.mp (M.abs_actionValue_le v s b)).2

@[simp] theorem bellmanOperatorBM_apply (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) (s : S) :
    M.bellmanOperatorBM hcost_cont hker v s = M.bellmanFun v s := rfl

/-- **Bellman optimality contraction on bounded measurable functions.** Under Carathéodory cost,
compact nonempty Effros-measurable admissible actions in a Polish Borel space, and setwise
continuity of the transition kernel in the action, `M.bellmanOperatorBM` is a `discount`-contraction
on the Banach space `BoundedMeasurable S` [schal1975]. This differs from [schal1975] by assuming
continuity in the action rather than only lower semicontinuity. -/
@[main_result, cite schal1975 "Theorem 3.2" (relation := adapted)]
theorem bellmanOperatorBM_contracting (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    ContractingWith M.discount (M.bellmanOperatorBM hcost_cont hker) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [BoundedMeasurable.dist_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s
  exact M.abs_bellmanFun_sub_le_of_bdd
    (M.continuous_actionValue_right hcost_cont hker v s).continuousOn
    (M.continuous_actionValue_right hcost_cont hker w s).continuousOn
    (fun a _ ↦ by simpa only [dist_eq_norm] using M.abs_actionValue_sub_le v w s a)

/-- The unique bounded measurable optimal value function, constructed by Banach's fixed-point
theorem. -/
noncomputable def optimalValueBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) : BoundedMeasurable S :=
  (M.bellmanOperatorBM_contracting hcost_cont hker).fixedPoint
    (M.bellmanOperatorBM hcost_cont hker)

theorem optimalValueBM_fixed (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker) =
      M.optimalValueBM hcost_cont hker :=
  (M.bellmanOperatorBM_contracting hcost_cont hker).fixedPoint_isFixedPt

theorem optimalValueBM_unique (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {v : BoundedMeasurable S}
    (hv : M.bellmanOperatorBM hcost_cont hker v = v) :
    v = M.optimalValueBM hcost_cont hker :=
  (M.bellmanOperatorBM_contracting hcost_cont hker).fixedPoint_unique hv

/-- **Existence of a measurable deterministic optimal stationary policy (Carathéodory /
setwise-continuous regime).** On an arbitrary measurable state space `S` and Polish Borel action
space `A`, with nonempty compact Effros-measurable admissible actions, bounded Carathéodory cost,
and a transition kernel setwise continuous in the action, there exists a measurable deterministic
stationary policy `f : S → A` taking values in `M.admissible s` that attains the unique bounded
measurable Bellman value `v* = M.optimalValueBM` for **every** initial probability measure `μ` and
is optimal against **every** admissible full-history randomized policy simultaneously
[schal1975]. This differs from [schal1975] by assuming continuity in the action rather than only
lower semicontinuity, so
that measurable Berge selection constructs the selector directly from Castaing representations and
Kuratowski–Ryll-Nardzewski. -/
@[main_result, cite schal1975 "Theorem 3.2" (relation := adapted)]
theorem exists_optimal_stationary_policy_of_caratheodory
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.actionValue (M.optimalValueBM hcost_cont hker) s (f s) =
        M.optimalValueBM hcost_cont hker s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        M.discountedReturn (deterministicPolicy f hf) μ =
          ∫ s, M.optimalValueBM hcost_cont hker s ∂μ) ∧
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure S) [IsProbabilityMeasure μ],
        M.IsAdmissiblePolicy π →
        M.discountedReturn (deterministicPolicy f hf) μ ≤ M.discountedReturn π μ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  set vstar := M.optimalValueBM hcost_cont hker
  have hfix : ∀ s, M.bellmanFun vstar s = vstar s := fun s ↦
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.optimalValueBM_fixed hcost_cont hker)
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (M.actionValue_measurable_left vstar)
    (M.continuous_actionValue_right hcost_cont hker vstar)
  have hmem : ∀ s, f s ∈ M.admissible s := fun s ↦ (hmin s).1
  have hbell_eq : ∀ s, M.actionValue vstar s (f s) = vstar s := fun s ↦
    (hmin s).2.trans (hfix s)
  have hbell_le : ∀ s a, a ∈ M.admissible s → vstar s ≤ M.actionValue vstar s a := by
    intro s a ha
    rw [← hfix s]
    exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
      (M.continuous_actionValue_right hcost_cont hker vstar s).continuousOn).bddBelow
      ⟨a, ha, rfl⟩
  have hret (μ : Measure S) [IsProbabilityMeasure μ] :
      M.discountedReturn (deterministicPolicy f hf) μ = ∫ s, vstar s ∂μ :=
    M.discountedReturn_deterministicPolicy_eq_of_bellman_eq μ vstar hf hmem
      (fun s ↦ (hbell_eq s).symm)
  refine ⟨f, hf, hmem, hbell_eq, hret, ?_⟩
  intro π _ _ μ _ hπ
  rw [hret μ]
  exact M.integral_le_discountedReturn_of_bellman_le π μ hπ vstar hbell_le

end Caratheodory

/-! ### Regime 2: Weakly continuous / Feller kernel and continuous cost (Maitra 1968 / Berge) -/

/-- A controlled transition kernel is weakly continuous (Feller) if integrating any bounded
continuous state function gives a jointly continuous function of `(s, a)`. -/
def WeaklyContinuousTransition [TopologicalSpace S] : Prop :=
  ∀ v : S →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ s', v s' ∂M.transition p)

section Feller

variable [TopologicalSpace S] [OpensMeasurableSpace S]
  [BorelSpace A] [PolishSpace A]

omit [OpensMeasurableSpace S] [BorelSpace A] [PolishSpace A] in
/-- Joint continuity of the action value in the weakly continuous (Feller) regime. -/
theorem continuous_actionValue_feller (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (v : S →ᵇ ℝ) :
    Continuous (Function.uncurry (M.actionValue v)) :=
  hcost.add ((hker v).const_mul _)

/-- The Bellman optimality operator on `S →ᵇ ℝ` in the weakly continuous (Feller) regime,
constructed via Berge's maximum theorem (`berge_continuous_minimumValue`). -/
noncomputable def bellmanOperatorCB (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (v : S →ᵇ ℝ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨M.bellmanFun v,
      ParametricOptimization.berge_continuous_minimumValue M.admissible
        (Function.uncurry (M.actionValue v)) M.isCompact_admissible M.nonempty_admissible hu hl
        (M.continuous_actionValue_feller hcost hker v).continuousOn⟩
    (2 * (M.costBound + M.discount * ‖v‖))
    (fun s t ↦ by
      have hval (u : S) : |M.bellmanFun v u| ≤ M.costBound + M.discount * ‖v‖ := by
        have hc : ContinuousOn (fun a ↦ M.actionValue v u a) (M.admissible u) :=
          ((M.continuous_actionValue_feller hcost hker v).comp
            (continuous_const.prodMk continuous_id)).continuousOn
        have hbd (a : A) : |M.actionValue v u a| ≤ M.costBound + M.discount * ‖v‖ := by
          have h := M.abs_actionValue_le (BoundedMeasurable.ofBoundedContinuous v) u a
          have hn : ‖BoundedMeasurable.ofBoundedContinuous v‖ ≤ ‖v‖ :=
            (BoundedMeasurable.norm_le_iff (norm_nonneg v)).mpr fun s' ↦ by
              simpa only [Real.norm_eq_abs, BoundedMeasurable.ofBoundedContinuous_apply] using
                BoundedContinuousFunction.norm_coe_le_norm v s'
          exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn M.discount_nonneg) _)
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · refine le_csInf ((M.nonempty_admissible u).image _) ?_
          rintro _ ⟨b, _, rfl⟩
          exact (abs_le.mp (hbd b)).1
        · obtain ⟨b, hb⟩ := M.nonempty_admissible u
          exact (csInf_le ((M.isCompact_admissible u).image_of_continuousOn hc).bddBelow
            ⟨b, hb, rfl⟩).trans (abs_le.mp (hbd b)).2
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by
        change |M.bellmanFun v s| + |M.bellmanFun v t| ≤ _
        linarith [hval s, hval t]))

omit [BorelSpace A] [PolishSpace A] in
@[simp] theorem bellmanOperatorCB_apply (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (v : S →ᵇ ℝ) (s : S) :
    M.bellmanOperatorCB hcost hker hu hl v s = M.bellmanFun v s := rfl

omit [BorelSpace A] [PolishSpace A] in
/-- **Bellman optimality contraction on bounded continuous functions (Feller / Maitra).** Under a
weakly continuous transition kernel, jointly continuous bounded cost, and upper and lower
hemicontinuous nonempty compact admissible correspondence, `M.bellmanOperatorCB` is a
`discount`-contraction on `S →ᵇ ℝ` [maitra1968]. This differs from [maitra1968] by assuming
continuity rather than semicontinuity of the cost and transition kernel. -/
@[main_result, cite maitra1968 "Theorem 2.1" (relation := adapted)]
theorem bellmanOperatorCB_contracting (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) :
    ContractingWith M.discount (M.bellmanOperatorCB hcost hker hu hl) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s
  have hcv : ContinuousOn (fun a ↦ M.actionValue v s a) (M.admissible s) :=
    ((M.continuous_actionValue_feller hcost hker v).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hcw : ContinuousOn (fun a ↦ M.actionValue w s a) (M.admissible s) :=
    ((M.continuous_actionValue_feller hcost hker w).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  simpa only [Real.dist_eq, bellmanOperatorCB_apply] using
    M.abs_bellmanFun_sub_le_of_bdd hcv hcw
      (fun a _ ↦ by simpa only [dist_eq_norm] using M.abs_actionValue_sub_le_bcf v w s a)

/-- The unique bounded continuous optimal value function in the weakly continuous (Feller)
regime, constructed by Banach's fixed-point theorem. -/
noncomputable def optimalValueCB (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) : S →ᵇ ℝ :=
  (M.bellmanOperatorCB_contracting hcost hker hu hl).fixedPoint
    (M.bellmanOperatorCB hcost hker hu hl)

omit [BorelSpace A] [PolishSpace A] in
theorem optimalValueCB_fixed (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) :
    M.bellmanOperatorCB hcost hker hu hl (M.optimalValueCB hcost hker hu hl) =
      M.optimalValueCB hcost hker hu hl :=
  (M.bellmanOperatorCB_contracting hcost hker hu hl).fixedPoint_isFixedPt

omit [BorelSpace A] [PolishSpace A] in
theorem optimalValueCB_unique (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) {v : S →ᵇ ℝ}
    (hv : M.bellmanOperatorCB hcost hker hu hl v = v) :
    v = M.optimalValueCB hcost hker hu hl :=
  (M.bellmanOperatorCB_contracting hcost hker hu hl).fixedPoint_unique hv

/-- **Existence of a measurable deterministic optimal stationary policy (Feller / Maitra).**
Under a weakly continuous (Feller) transition kernel, jointly continuous bounded cost, and
continuous (upper and lower hemicontinuous) nonempty compact admissible correspondence into a
Polish Borel action space, there exists a measurable deterministic stationary policy `f : S → A`
attaining the unique bounded continuous Bellman value `v* = M.optimalValueCB` for every initial
probability measure `μ` and dominating every admissible full-history randomized policy `π`
[maitra1968]. This differs from [maitra1968] by assuming continuity rather than semicontinuity
and using measurable Berge selection over varying compact fibers. -/
@[main_result, cite maitra1968 "Theorem 2.1" (relation := adapted)]
theorem exists_optimal_stationary_policy_of_feller
    (hcost : Continuous (Function.uncurry M.cost)) (hker : M.WeaklyContinuousTransition)
    (hu : UpperHemicontinuous M.admissible) (hl : LowerHemicontinuous M.admissible) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.actionValue (M.optimalValueCB hcost hker hu hl) s (f s) =
        M.optimalValueCB hcost hker hu hl s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        M.discountedReturn (deterministicPolicy f hf) μ =
          ∫ s, M.optimalValueCB hcost hker hu hl s ∂μ) ∧
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure S) [IsProbabilityMeasure μ],
        M.IsAdmissiblePolicy π →
        M.discountedReturn (deterministicPolicy f hf) μ ≤ M.discountedReturn π μ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  set vstar := M.optimalValueCB hcost hker hu hl
  let vBM := BoundedMeasurable.ofBoundedContinuous vstar
  have hfix : ∀ s, M.bellmanFun vstar s = vstar s := fun s ↦
    congrArg (fun g : S →ᵇ ℝ ↦ g s) (M.optimalValueCB_fixed hcost hker hu hl)
  have hQcont : Continuous (Function.uncurry (M.actionValue vstar)) :=
    M.continuous_actionValue_feller hcost hker vstar
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible
    (Correspondence.isEffrosMeasurable_of_lowerHemicontinuous hl)
    (fun a ↦ (hQcont.comp (continuous_id.prodMk continuous_const)).measurable)
    (fun s ↦ hQcont.comp (continuous_const.prodMk continuous_id))
  have hmem : ∀ s, f s ∈ M.admissible s := fun s ↦ (hmin s).1
  have hbell_eq : ∀ s, M.actionValue vstar s (f s) = vstar s := fun s ↦
    (hmin s).2.trans (hfix s)
  have hbell_le : ∀ s a, a ∈ M.admissible s → vstar s ≤ M.actionValue vstar s a := by
    intro s a ha
    rw [← hfix s]
    exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
      (hQcont.comp (continuous_const.prodMk continuous_id)).continuousOn).bddBelow
      ⟨a, ha, rfl⟩
  have hret (μ : Measure S) [IsProbabilityMeasure μ] :
      M.discountedReturn (deterministicPolicy f hf) μ = ∫ s, vstar s ∂μ :=
    M.discountedReturn_deterministicPolicy_eq_of_bellman_eq μ vBM hf hmem
      (fun s ↦ (hbell_eq s).symm)
  refine ⟨f, hf, hmem, hbell_eq, hret, ?_⟩
  intro π _ _ μ _ hπ
  rw [hret μ]
  exact M.integral_le_discountedReturn_of_bellman_le π μ hπ vBM hbell_le

end Feller

end OptimizationDynamics.GeneralMDP
