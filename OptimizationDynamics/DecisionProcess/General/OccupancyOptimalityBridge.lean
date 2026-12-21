/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.LinearProgramming
import OptimizationDynamics.DecisionProcess.General.KernelsAndPolicies
import OptimizationDynamics.Meta.Provenance

/-!
# General MDP Optimality and Occupancy Measure Optimization Bridge (`26.11`)

Upgrades the `26.11` bridge (`OptimizationDynamics/DecisionProcess/Finite/Occupancy.lean`) from
finite MDPs to arbitrary measurable state spaces `S` and Polish Standard-Borel action spaces `A`,
connecting dynamic-programming optimality, infinite-dimensional occupancy-measure linear
programming, and Lagrangian saddle-point duality (`[puterman1994]`, `[hernandezlerma1996]`):

* **`mdp_value_eq_occupancy_lp_inf_eq_dual_sup`**: exact three-way equality and attainment between
  the optimal discounted MDP return over all admissible full-history randomized policies, the
  primal occupancy-measure LP infimum over `M.IsDiscountedFlow μ`, and the dual
  Bellman-subsolution LP supremum over `M.IsBellmanSubsolutionBM`, all equal to
  `∫ s, M.optimalValueBM hcost_cont hker s ∂μ`.
* **`occupancy_measure_optimal_iff_policy_optimal`**: for any admissible full-history randomized
  policy `π` (and in particular any admissible stationary Markov kernel `κ`), its occupation
  measure minimizes the occupancy LP if and only if `π` achieves optimal discounted return against
  all admissible full-history policies, if and only if the Bellman advantage
  `M.actionValue v* p.1 p.2 - v* p.1` vanishes `(M.occupationMeasure π μ)`-almost everywhere.
* **`occupancy_lagrangian_saddle_point_iff_optimal`**: exact infinite-dimensional Lagrangian
  saddle-point characterization of `(ν, v)` over **all** admissible probability measures
  `ν : Measure (S × A)` (with flow balance dualized rather than imposed as a hard constraint!)
  and **all** bounded measurable multipliers `v : BoundedMeasurable S`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- The unnormalized discounted occupancy-measure Lagrangian over finite admissible measures `η`
on `S × A` and bounded measurable dual multipliers `v : BoundedMeasurable S`:
`L(η, v) = ∫ v dμ + ∫ (Q_v(s, a) - v(s)) dη`. -/
noncomputable def occupancyLagrangian (μ : Measure S) (η : Measure (S × A))
    (v : BoundedMeasurable S) : ℝ :=
  ∫ s, v s ∂μ + ∫ p : S × A, (M.actionValue v p.1 p.2 - v p.1) ∂η

/-- Indicator of a measurable set `B : Set S` as a `BoundedMeasurable S`. -/
private noncomputable def indicatorBM {B : Set S} (hB : MeasurableSet B) : BoundedMeasurable S where
  toFun := B.indicator (fun _ : S ↦ (1 : ℝ))
  measurable_toFun := measurable_const.indicator hB
  exists_bound := ⟨1, fun s ↦ by by_cases hs : s ∈ B <;> simp [hs]⟩

private lemma measurable_actionValue_sub_bm (v : BoundedMeasurable S) :
    Measurable (fun p : S × A ↦ M.actionValue v p.1 p.2 - v p.1) := by
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  exact (M.measurable_cost.add (hm_int.const_mul (M.discount : ℝ))).sub
    (v.measurable.comp measurable_fst)

private lemma integrable_actionValue_sub_bm {η : Measure (S × A)} [IsFiniteMeasure η]
    (v : BoundedMeasurable S) :
    Integrable (fun p : S × A ↦ M.actionValue v p.1 p.2 - v p.1) η :=
  Integrable.of_bound (M.measurable_actionValue_sub_bm v).aestronglyMeasurable
    (M.costBound + (1 + (M.discount : ℝ)) * ‖v‖)
    (Eventually.of_forall fun p ↦ by
      simpa only [Real.norm_eq_abs] using
        (abs_sub _ _).trans (by
          have h1 := M.abs_actionValue_le v p.1 p.2
          have h2 := v.abs_apply_le_norm p.1
          linarith))

/-- **Three-way MDP optimality ↔ primal occupancy LP ↔ dual Bellman LP bridge (`26.11`,
`[puterman1994]`, `[hernandezlerma1996]`).** On an arbitrary measurable state space `S` and Polish
Standard-Borel action space `A`, under Carathéodory cost and setwise action-continuity of the
transition kernel, for every initial probability measure `μ`:
1. the optimal discounted return `V*(μ) = ∫ v* dμ` equals both the primal occupancy LP infimum
   over `M.IsDiscountedFlow μ` and the dual Bellman-subsolution LP supremum over
   `M.IsBellmanSubsolutionBM`,
2. all three optimization problems attain their optima (at a deterministic stationary policy, its
   occupation measure `ν*`, and `v* = M.optimalValueBM`).

This formalization differs from `[puterman1994]` Theorem 6.2.10 by unifying the
Ionescu–Tulcea full-history value, the primal occupancy LP, and the dual Bellman LP as an exact
three-way equality with simultaneous attainment on arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.2.10, occupancy LP and MDP optimality"
  (relation := adapted)]
theorem mdp_value_eq_occupancy_lp_inf_eq_dual_sup [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    let vstar := M.optimalValueBM hcost_cont hker
    let opt := ∫ s, vstar s ∂μ
    let primalVals : Set ℝ :=
      {r | ∃ ν, M.IsDiscountedFlow μ ν ∧
        r = (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν}
    let dualVals : Set ℝ :=
      {r | ∃ v : BoundedMeasurable S, M.IsBellmanSubsolutionBM v ∧ r = ∫ s, v s ∂μ}
    (sInf primalVals = opt ∧ opt ∈ primalVals) ∧
    (sSup dualVals = opt ∧ opt ∈ dualVals) ∧
    (∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      M.discountedReturn (deterministicPolicy f hf) μ = opt ∧
      M.occupationMeasure (deterministicPolicy f hf) μ ∈
        {ν | M.IsDiscountedFlow μ ν ∧
          (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν = opt} ∧
      ∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)],
        M.IsAdmissiblePolicy π →
        opt ≤ M.discountedReturn π μ) := by
  intro vstar opt primalVals dualVals
  obtain ⟨νstar, hνstar, hνval, hνopt⟩ := M.occupancy_linear_program_general hcost_cont hker μ
  have hmem_p : opt ∈ primalVals := ⟨νstar, hνstar, hνval.symm⟩
  have hbdd_p : BddBelow primalVals :=
    ⟨opt, by
      rintro _ ⟨ν', hν', rfl⟩
      exact hνval.symm.trans_le (hνopt ν' hν')⟩
  have hsInf : sInf primalVals = opt :=
    le_antisymm (csInf_le hbdd_p hmem_p) (le_csInf ⟨opt, hmem_p⟩ (by
      rintro _ ⟨ν', hν', rfl⟩
      exact hνval.symm.trans_le (hνopt ν' hν')))
  have hmem_d : opt ∈ dualVals :=
    ⟨vstar, M.optimalValueBM_isBellmanSubsolutionBM hcost_cont hker, rfl⟩
  have hbdd_d : BddAbove dualVals :=
    ⟨opt, by
      rintro _ ⟨v, hv, rfl⟩
      exact integral_mono (v.integrable μ) (vstar.integrable μ)
        (hv.le_optimalValueBM M hcost_cont hker)⟩
  have hsSup : sSup dualVals = opt :=
    le_antisymm (csSup_le ⟨opt, hmem_d⟩ (by
      rintro _ ⟨v, hv, rfl⟩
      exact integral_mono (v.integrable μ) (vstar.integrable μ)
        (hv.le_optimalValueBM M hcost_cont hker))) (le_csSup hbdd_d hmem_d)
  obtain ⟨f, hf, hmem, _, hret, hdom⟩ :=
    M.exists_optimal_stationary_policy_of_caratheodory hcost_cont hker
  refine ⟨⟨hsInf, hmem_p⟩, ⟨hsSup, hmem_d⟩, f, hf, hmem, hret μ,
    ⟨M.occupationMeasure_isDiscountedFlow (deterministicPolicy f hf) μ
      (M.isAdmissiblePolicy_deterministicPolicy hf hmem), ?_⟩, fun π _ _ hπ ↦ ?_⟩
  · rw [← M.discountedReturn_eq_integral_occupationMeasure (deterministicPolicy f hf) μ, hret μ]
  · exact (hret μ).symm.trans_le (hdom π μ hπ)

/-- **Policy optimality ↔ occupancy LP optimality ↔ complementary slackness bridge (`26.11`,
`[puterman1994]`).** For any admissible full-history randomized policy `π`, the following are
equivalent:
1. `M.occupationMeasure π μ` solves the occupancy-measure LP over all `M.IsDiscountedFlow μ`,
2. `π` achieves optimal discounted return against all admissible full-history policies,
3. the Bellman advantage `M.actionValue v* p.1 p.2 - v* p.1` vanishes
   `(M.occupationMeasure π μ)`-almost everywhere.

This formalization differs from `[puterman1994]` Theorem 6.2.10 by establishing the full
three-way iff directly for arbitrary full-history randomized policies on measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.2.10, policy and occupancy equivalence"
  (relation := adapted)]
theorem occupancy_measure_optimal_iff_policy_optimal [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (hπ : M.IsAdmissiblePolicy π) :
    let ν := M.occupationMeasure π μ
    let vstar := M.optimalValueBM hcost_cont hker
    ((∀ ν', M.IsDiscountedFlow μ ν' →
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν ≤
          (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν') ↔
      (∀ (π' : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π'.initial] [∀ n, IsMarkovKernel (π'.continuation n)],
        M.IsAdmissiblePolicy π' → M.discountedReturn π μ ≤ M.discountedReturn π' μ)) ∧
    ((∀ ν', M.IsDiscountedFlow μ ν' →
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν ≤
          (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν') ↔
      ∀ᵐ p ∂ν, M.actionValue vstar p.1 p.2 = vstar p.1) := by
  intro ν vstar
  have hflow : M.IsDiscountedFlow μ ν := M.occupationMeasure_isDiscountedFlow π μ hπ
  have hvsub : M.IsBellmanSubsolutionBM vstar :=
    M.optimalValueBM_isBellmanSubsolutionBM hcost_cont hker
  obtain ⟨νstar, hνstar, hνval, _⟩ := M.occupancy_linear_program_general hcost_cont hker μ
  obtain ⟨f, hf, hmem, _, hret, _⟩ :=
    M.exists_optimal_stationary_policy_of_caratheodory hcost_cont hker
  have hf_adm : M.IsAdmissiblePolicy (deterministicPolicy f hf) :=
    M.isAdmissiblePolicy_deterministicPolicy hf hmem
  have hval_eq : M.discountedReturn π μ = (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν :=
    M.discountedReturn_eq_integral_occupationMeasure π μ
  have hlp_iff_eq :
      (∀ ν', M.IsDiscountedFlow μ ν' →
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν ≤
          (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν') ↔
      ∫ s, vstar s ∂μ = (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν :=
    ⟨fun h ↦ le_antisymm (hflow.weak_duality M hvsub) (by rw [← hνval]; exact h νstar hνstar),
     fun heq ν' hν' ↦ by rw [← heq]; exact hν'.weak_duality M hvsub⟩
  refine ⟨?_, hlp_iff_eq.trans (M.complementary_slackness_optimal hflow hvsub)⟩
  rw [hlp_iff_eq]
  constructor
  · intro heq π' _ _ hπ'
    rw [hval_eq, ← heq, M.discountedReturn_eq_integral_occupationMeasure π' μ]
    exact (M.occupationMeasure_isDiscountedFlow π' μ hπ').weak_duality M hvsub
  · intro hopt
    have hle := hopt (deterministicPolicy f hf) hf_adm
    rw [hval_eq, hret μ] at hle
    exact le_antisymm (hflow.weak_duality M hvsub) hle

/-- **Infinite-dimensional occupancy Lagrangian saddle-point bridge (`26.11`,
`[hernandezlerma1996]`, `[puterman1994]`).** Over **all** finite measures `η` on `S × A`
supported a.e. on the admissible graph (with the unnormalized discounted flow balance constraint
dualized rather than imposed!) and **all** bounded measurable multipliers `v : BoundedMeasurable S`,
`(η, v)` is a saddle point of `M.occupancyLagrangian μ` if and only if `η` is a feasible
unnormalized discounted flow, `v` is a feasible Bellman subsolution, and `(η, v)` achieves zero
duality gap `∫ s, v s ∂μ = ∫ p, M.cost p.1 p.2 ∂η`.

This formalization differs from `[hernandezlerma1996]` Section 6.3 by proving both the discounted
flow-balance equation (testing `v ± 1_B`) and dual Bellman feasibility (testing `η + δ_{(s, a)}`
and `0`) directly from the saddle-point inequalities on arbitrary measurable state spaces. -/
@[main_result, cite hernandezlerma1996 "Section 6.3, occupancy Lagrangian saddle point"
  (relation := adapted)]
theorem occupancy_lagrangian_saddle_point_iff_optimal [BorelSpace A] [PolishSpace A]
    {μ : Measure S} [IsProbabilityMeasure μ]
    {η : Measure (S × A)} [IsFiniteMeasure η]
    (hadm : η {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0)
    (v : BoundedMeasurable S) :
    ((∀ w : BoundedMeasurable S,
        M.occupancyLagrangian μ η w ≤ M.occupancyLagrangian μ η v) ∧
     (∀ η' : Measure (S × A), IsFiniteMeasure η' →
        η' {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 →
        M.occupancyLagrangian μ η v ≤ M.occupancyLagrangian μ η' v)) ↔
    (M.IsUnnormalizedDiscountedFlow μ η ∧ M.IsBellmanSubsolutionBM v ∧
      ∫ s, v s ∂μ = ∫ p, M.cost p.1 p.2 ∂η) := by
  have hL_lin : ∀ w₁ w₂ : BoundedMeasurable S,
      M.occupancyLagrangian μ η (w₁ + w₂) - M.occupancyLagrangian μ η w₁ =
        ∫ s, w₂ s ∂μ +
          ∫ p : S × A, ((M.discount : ℝ) * (∫ s', w₂ s' ∂M.transition p) - w₂ p.1) ∂η := by
    intro w₁ w₂
    have hm₂ : Measurable (fun p : S × A ↦ ∫ s', w₂ s' ∂M.transition p) :=
      ((w₂.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
    have hi₂ : Integrable (fun p : S × A ↦
        (M.discount : ℝ) * (∫ s', w₂ s' ∂M.transition p) - w₂ p.1) η :=
      Integrable.of_bound ((hm₂.const_mul _).sub (w₂.measurable.comp measurable_fst)
        |>.aestronglyMeasurable) ((1 + (M.discount : ℝ)) * ‖w₂‖) (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |∫ s', w₂ s' ∂M.transition p| ≤ ‖w₂‖ := w₂.abs_integral_le_norm (M.transition p)
        have h2 : |w₂ p.1| ≤ ‖w₂‖ := w₂.abs_apply_le_norm p.1
        have h3 := abs_sub ((M.discount : ℝ) * ∫ s', w₂ s' ∂M.transition p) (w₂ p.1)
        rw [abs_mul, abs_of_nonneg M.discount_nonneg] at h3
        nlinarith [M.discount_nonneg])
    have hpt : (fun p : S × A ↦ M.actionValue (w₁ + w₂) p.1 p.2 - (w₁ + w₂) p.1) =
        fun p ↦ (M.actionValue w₁ p.1 p.2 - w₁ p.1) +
          ((M.discount : ℝ) * (∫ s', w₂ s' ∂M.transition p) - w₂ p.1) := funext fun p ↦ by
      dsimp only [actionValue]
      have hadd_i : ∫ s', (w₁ + w₂) s' ∂M.transition p =
          (∫ s', w₁ s' ∂M.transition p) + ∫ s', w₂ s' ∂M.transition p :=
        integral_add (w₁.integrable _) (w₂.integrable _)
      change M.cost p.1 p.2 + (M.discount : ℝ) * (∫ s', (w₁ + w₂) s' ∂M.transition p) -
          (w₁ p.1 + w₂ p.1) = _
      rw [hadd_i]; ring
    dsimp only [occupancyLagrangian]
    have hadd_f : ∫ p : S × A, (M.actionValue (⇑(w₁ + w₂)) p.1 p.2 - (w₁ + w₂) p.1) ∂η =
        (∫ p : S × A, (M.actionValue w₁ p.1 p.2 - w₁ p.1) ∂η) +
          ∫ p : S × A, ((M.discount : ℝ) * (∫ s', w₂ s' ∂M.transition p) - w₂ p.1) ∂η := by
      change ∫ p : S × A, (M.actionValue (⇑w₁ + ⇑w₂) p.1 p.2 - (w₁ + w₂) p.1) ∂η = _
      rw [hpt]; exact integral_add (M.integrable_actionValue_sub_bm w₁) hi₂
    rw [show ∫ s, (w₁ + w₂) s ∂μ = (∫ s, w₁ s ∂μ) + ∫ s, w₂ s ∂μ from
      integral_add (w₁.integrable μ) (w₂.integrable μ), hadd_f]
    ring
  have hL_flow : ∀ {η' : Measure (S × A)}, M.IsUnnormalizedDiscountedFlow μ η' →
      ∀ w : BoundedMeasurable S,
        M.occupancyLagrangian μ η' w = ∫ p, M.cost p.1 p.2 ∂η' := by
    intro η' hη' w
    have := hη'.isFinite
    have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
      rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
      simp
    have hν' := (M.isUnnormalizedDiscountedFlow_iff_isDiscountedFlow).mp hη'
    have := hν'.isProbability
    have hadv := M.advantage_identity_of_balance hν'.balance w
    have hscale : ∫ p : S × A, (M.actionValue w p.1 p.2 - w p.1)
        ∂((1 - (M.discount : ℝ≥0∞)) • η') =
        (1 - (M.discount : ℝ)) * ∫ p : S × A, (M.actionValue w p.1 p.2 - w p.1) ∂η' := by
      rw [integral_smul_measure, hcoef, smul_eq_mul]
    have hcost_sc : ∫ p : S × A, M.cost p.1 p.2 ∂((1 - (M.discount : ℝ≥0∞)) • η') =
        (1 - (M.discount : ℝ)) * ∫ p : S × A, M.cost p.1 p.2 ∂η' := by
      rw [integral_smul_measure, hcoef, smul_eq_mul]
    rw [hscale, hcost_sc] at hadv
    have hne : 1 - (M.discount : ℝ) ≠ 0 := M.one_sub_discount_pos.ne'
    dsimp only [occupancyLagrangian]
    field_simp [hne] at hadv
    linarith
  constructor
  · rintro ⟨hmax, hmin⟩
    have hzero_lin : ∀ w : BoundedMeasurable S,
        ∫ s, w s ∂μ +
          ∫ p : S × A, ((M.discount : ℝ) * (∫ s', w s' ∂M.transition p) - w p.1) ∂η = 0 := by
      intro w
      have h1 : ∫ s, w s ∂μ +
          ∫ p : S × A, ((M.discount : ℝ) * (∫ s', w s' ∂M.transition p) - w p.1) ∂η ≤ 0 := by
        rw [← hL_lin v w]; linarith [hmax (v + w)]
      have h2 : ∫ s, (-w) s ∂μ +
          ∫ p : S × A, ((M.discount : ℝ) * (∫ s', (-w) s' ∂M.transition p) - (-w) p.1) ∂η ≤ 0 := by
        rw [← hL_lin v (-w)]; linarith [hmax (v + -w)]
      have hneg : ∫ s, (-w) s ∂μ +
          ∫ p : S × A, ((M.discount : ℝ) * (∫ s', (-w) s' ∂M.transition p) - (-w) p.1) ∂η =
          -(∫ s, w s ∂μ +
          ∫ p : S × A, ((M.discount : ℝ) * (∫ s', w s' ∂M.transition p) - w p.1) ∂η) := by
        have hi1 : ∫ s, (-w) s ∂μ = -(∫ s, w s ∂μ) := integral_neg _
        have hi2 : ∫ p : S × A,
            ((M.discount : ℝ) * (∫ s', (-w) s' ∂M.transition p) - (-w) p.1) ∂η =
            -(∫ p : S × A,
              ((M.discount : ℝ) * (∫ s', w s' ∂M.transition p) - w p.1) ∂η) := by
          rw [show (fun p : S × A ↦
              (M.discount : ℝ) * (∫ s', (-w) s' ∂M.transition p) - (-w) p.1) =
              fun p ↦ -((M.discount : ℝ) * (∫ s', w s' ∂M.transition p) - w p.1) from
            funext fun p ↦ by
              change (M.discount : ℝ) * (∫ s', -w s' ∂M.transition p) - (-w p.1) = _
              rw [integral_neg]; ring,
            integral_neg]
        rw [hi1, hi2]; ring
      linarith
    have hbal : η.fst = μ + (M.discount : ℝ≥0∞) • (M.transition ∘ₘ η) := by
      ext B hB
      have h0 := hzero_lin (indicatorBM hB)
      have hmu_B : ∫ s, indicatorBM hB s ∂μ = (μ B).toReal := by
        change ∫ s, B.indicator (fun _ : S ↦ (1 : ℝ)) s ∂μ = (μ B).toReal
        rw [integral_indicator_const _ hB]; simp [Measure.real]
      have hm_B : (fun p : S × A ↦ ∫ s', indicatorBM hB s' ∂M.transition p) =
          fun p ↦ (M.transition p B).toReal := funext fun p ↦ by
        change ∫ s', B.indicator (fun _ : S ↦ (1 : ℝ)) s' ∂M.transition p = _
        rw [integral_indicator_const _ hB]; simp [Measure.real]
      have hi_tr : Integrable (fun p : S × A ↦ (M.transition p B).toReal) η :=
        Integrable.of_bound ((M.transition.measurable_coe hB).ennreal_toReal.aestronglyMeasurable) 1
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
      have hi_fst : Integrable (fun p : S × A ↦ indicatorBM hB p.1) η :=
        Integrable.of_bound (((indicatorBM hB).measurable.comp measurable_fst).aestronglyMeasurable)
          1 (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs]; by_cases hp : p.1 ∈ B <;> simp [indicatorBM, hp])
      have hbind_B : ∫ p : S × A, (M.transition p B).toReal ∂η =
          ((M.transition ∘ₘ η) B).toReal := by
        rw [Measure.bind_apply hB M.transition.aemeasurable,
          integral_toReal (M.transition.measurable_coe hB).aemeasurable
            (Eventually.of_forall fun p ↦ measure_lt_top _ _)]
      have hfst_B : ∫ p : S × A, indicatorBM hB p.1 ∂η = (η.fst B).toReal := by
        have hcomp : (fun p : S × A ↦ indicatorBM hB p.1) =
            (Prod.fst ⁻¹' B).indicator (fun _ : S × A ↦ (1 : ℝ)) := funext fun p ↦ by
          by_cases hp : p.1 ∈ B <;> simp [indicatorBM, hp]
        rw [hcomp, integral_indicator_const _ (measurable_fst hB), Measure.fst_apply hB]
        simp [Measure.real]
      have h0_eq : ∫ p : S × A,
          ((M.discount : ℝ) * (∫ s', indicatorBM hB s' ∂M.transition p) - indicatorBM hB p.1) ∂η =
          ∫ p : S × A, ((M.discount : ℝ) * (M.transition p B).toReal - indicatorBM hB p.1) ∂η :=
        congrArg (fun fn : S × A → ℝ ↦ ∫ p : S × A, fn p ∂η)
          (funext fun p ↦ by rw [congrFun hm_B p])
      rw [hmu_B, h0_eq, integral_sub (hi_tr.const_mul _) hi_fst, integral_const_mul,
        hbind_B, hfst_B] at h0
      have hreal : (η.fst B).toReal =
          (μ B).toReal + (M.discount : ℝ) * ((M.transition ∘ₘ η) B).toReal := by linarith
      have hne1 : η.fst B ≠ ⊤ := measure_ne_top _ _
      have hne2 : (μ + (M.discount : ℝ≥0∞) • (M.transition ∘ₘ η)) B ≠ ⊤ := by
        rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        exact ENNReal.add_ne_top.mpr
          ⟨measure_ne_top _ _, ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)⟩
      refine (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp ?_
      rw [hreal, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        ENNReal.toReal_add (measure_ne_top _ _)
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.coe_toReal]
    have hflow : M.IsUnnormalizedDiscountedFlow μ η := ⟨inferInstance, hadm, hbal⟩
    have hvsub : M.IsBellmanSubsolutionBM v := by
      intro s a ha
      let η' : Measure (S × A) := η + Measure.dirac (s, a)
      have hdir_adm : (Measure.dirac (s, a)) {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
        rw [Measure.dirac_apply' _ M.measurableSet_admissible_graph.compl]
        simp [ha]
      have hη'_adm : η' {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
        dsimp only [η']; rw [Measure.add_apply, hadm, hdir_adm, add_zero]
      have hle := hmin η' inferInstance hη'_adm
      dsimp only [occupancyLagrangian, η'] at hle
      rw [integral_add_measure (M.integrable_actionValue_sub_bm v)
        (M.integrable_actionValue_sub_bm v),
        integral_dirac' _ (s, a) (M.measurable_actionValue_sub_bm v).stronglyMeasurable] at hle
      linarith
    have hle0 : M.occupancyLagrangian μ η v ≤ ∫ s, v s ∂μ := by
      have h0 := hmin 0 inferInstance (by simp)
      simpa only [occupancyLagrangian, integral_zero_measure, add_zero] using h0
    have hge0 : 0 ≤ ∫ p : S × A, (M.actionValue v p.1 p.2 - v p.1) ∂η :=
      integral_nonneg_of_ae (by
        filter_upwards [ae_iff.mpr hadm] with p hp
        exact sub_nonneg.mpr (hvsub p.1 p.2 hp))
    have hgap_int : ∫ p : S × A, (M.actionValue v p.1 p.2 - v p.1) ∂η = 0 := by
      dsimp only [occupancyLagrangian] at hle0; linarith
    have hgap : ∫ s, v s ∂μ = ∫ p, M.cost p.1 p.2 ∂η := by
      have hf := hL_flow hflow v
      dsimp only [occupancyLagrangian] at hf
      rw [hgap_int, add_zero] at hf
      exact hf
    exact ⟨hflow, hvsub, hgap⟩
  · rintro ⟨hflow, hvsub, heq⟩
    have hL_eq : ∀ w : BoundedMeasurable S,
        M.occupancyLagrangian μ η w = ∫ s, v s ∂μ := fun w ↦ by
      rw [hL_flow hflow w, heq]
    refine ⟨fun w ↦ by rw [hL_eq w, hL_eq v], fun η' hfin' hadm' ↦ ?_⟩
    rw [hL_eq v]
    dsimp only [occupancyLagrangian]
    have hnonneg : 0 ≤ ∫ p : S × A, (M.actionValue v p.1 p.2 - v p.1) ∂η' :=
      integral_nonneg_of_ae (by
        filter_upwards [ae_iff.mpr hadm'] with p hp
        exact sub_nonneg.mpr (hvsub p.1 p.2 hp))
    linarith

end OptimizationDynamics.GeneralMDP
