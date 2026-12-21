/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.OccupancyFlow
import OptimizationDynamics.Meta.Provenance

/-!
# Linear programming formulation and strong duality for general discounted MDPs

For any general discounted MDP `M` on an arbitrary measurable state space `S` and Polish
Standard-Borel action space `A`, this module extends `Finite.Occupancy` and
`Finite.OccupancyPolicy` to full measurable-state generality (`14.27`, `14.28`):

* **Dual Bellman subsolutions**: `M.IsBellmanSubsolutionBM v` states
  `v s ≤ Q_v(s, a)` for all `s` and `a ∈ Γ(s)`. Every bounded measurable subsolution lies below
  `M.optimalValueBM`, and `M.optimalValueBM` is itself feasible.
* **Primal occupancy LP attainment (`14.27`)**: `occupancy_linear_program_general` constructs a
  feasible normalized discounted occupancy flow `ν*` attaining the minimum cost `∫ v* dμ` across
  all feasible flows (with an unnormalized counterpart `occupancy_linear_program_unnormalized`).
* **Strong LP duality & complementary slackness (`14.28`)**: `occupancy_strong_duality_general`
  establishes zero duality gap and attained primal–dual optima `(ν*, v*)` between feasible
  discounted flows and bounded measurable Bellman subsolutions. `complementary_slackness_optimal`
  characterizes optimality by `ν`-a.e. vanishing Bellman advantage `v(s) = Q_v(s, a)`
  [puterman1994].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Dual Bellman subsolutions -/

/-- Dual feasibility for the discounted MDP linear program: a bounded measurable value function
`v : BoundedMeasurable S` satisfying `v(s) ≤ c(s, a) + γ ∫ v(s') P(ds'|s,a)` for every state
`s` and admissible action `a ∈ M.admissible s`. -/
def IsBellmanSubsolutionBM (v : BoundedMeasurable S) : Prop :=
  ∀ s, ∀ a ∈ M.admissible s, v s ≤ M.actionValue v s a

/-- Monotonicity of the Carathéodory Bellman optimality operator on `BoundedMeasurable S`. -/
theorem bellmanOperatorBM_mono [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    Monotone (M.bellmanOperatorBM hcost_cont hker) := by
  intro v w hvw s
  change ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.actionValue v)) s ≤
    ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.actionValue w)) s
  have hcw := M.continuous_actionValue_right hcost_cont hker w s
  have hbdd := ((M.isCompact_admissible s).image_of_continuousOn hcw.continuousOn).bddBelow
  refine le_csInf ((M.nonempty_admissible s).image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  have hcv := M.continuous_actionValue_right hcost_cont hker v s
  have hbdd_v := ((M.isCompact_admissible s).image_of_continuousOn hcv.continuousOn).bddBelow
  have hle_a : M.actionValue v s a ≤ M.actionValue w s a := by
    dsimp only [actionValue]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (integral_mono (v.integrable _) (w.integrable _) hvw) M.discount_nonneg) _
  exact (csInf_le hbdd_v ⟨a, ha, rfl⟩).trans hle_a

/-- Pointwise comparison with the optimal value: if `v ≤ T v`, then `v ≤ v*`. -/
theorem le_optimalValueBM_of_le_bellman [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {v : BoundedMeasurable S}
    (hv : v ≤ M.bellmanOperatorBM hcost_cont hker v) :
    v ≤ M.optimalValueBM hcost_cont hker := by
  have hiter (k : ℕ) : v ≤ (M.bellmanOperatorBM hcost_cont hker)^[k] v := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hv.trans (M.bellmanOperatorBM_mono hcost_cont hker ih)
  intro s
  have htend : Tendsto (fun k ↦ ((M.bellmanOperatorBM hcost_cont hker)^[k] v) s) atTop
      (𝓝 (M.optimalValueBM hcost_cont hker s)) := by
    have h := (M.bellmanOperatorBM_contracting hcost_cont hker).tendsto_iterate_fixedPoint v
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt
      (((M.bellmanOperatorBM hcost_cont hker)^[k] v -
        M.optimalValueBM hcost_cont hker).abs_apply_le_norm s)
      (by simpa only [dist_eq_norm, optimalValueBM] using hN k hk)
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k s)

/-- Every bounded measurable Bellman subsolution is pointwise dominated by `M.optimalValueBM`. -/
theorem IsBellmanSubsolutionBM.le_optimalValueBM [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {v : BoundedMeasurable S}
    (hv : M.IsBellmanSubsolutionBM v) :
    v ≤ M.optimalValueBM hcost_cont hker := by
  refine M.le_optimalValueBM_of_le_bellman hcost_cont hker fun s ↦ ?_
  exact le_csInf ((M.nonempty_admissible s).image _) (by rintro _ ⟨a, ha, rfl⟩; exact hv s a ha)

/-- `M.optimalValueBM` is a feasible dual Bellman subsolution. -/
theorem optimalValueBM_isBellmanSubsolutionBM [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    M.IsBellmanSubsolutionBM (M.optimalValueBM hcost_cont hker) := by
  intro s a ha
  have hfix : M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker) s =
      M.optimalValueBM hcost_cont hker s :=
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.optimalValueBM_fixed hcost_cont hker)
  rw [← hfix]
  have hc := M.continuous_actionValue_right hcost_cont hker (M.optimalValueBM hcost_cont hker) s
  exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc.continuousOn).bddBelow
    ⟨a, ha, rfl⟩

/-! ### Primal occupancy LP attainment and strong duality (`14.27`, `14.28`) -/

/-- **Primal discounted occupancy linear program attainment (`14.27`).** On an arbitrary measurable
state space `S` and Polish Standard-Borel action space `A`, under Carathéodory cost and setwise
action-continuity of the transition kernel, the normalized discounted occupancy LP attains its
exact minimum value `∫ v* dμ` at a feasible flow `ν*` [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, linear programming formulation"
  (relation := generalizes)]
theorem occupancy_linear_program_general [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ ν : Measure (S × A),
      M.IsDiscountedFlow μ ν ∧
      (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν =
        ∫ s, M.optimalValueBM hcost_cont hker s ∂μ ∧
      ∀ ν', M.IsDiscountedFlow μ ν' →
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν ≤
          (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν' := by
  obtain ⟨f, hf, hmem, _, hret, _⟩ :=
    M.exists_optimal_stationary_policy_of_caratheodory hcost_cont hker
  have hadm : M.IsAdmissiblePolicy (deterministicPolicy f hf) :=
    M.isAdmissiblePolicy_deterministicPolicy hf hmem
  let ν := M.occupationMeasure (deterministicPolicy f hf) μ
  have hflow : M.IsDiscountedFlow μ ν :=
    M.occupationMeasure_isDiscountedFlow (deterministicPolicy f hf) μ hadm
  have hval : (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν =
      ∫ s, M.optimalValueBM hcost_cont hker s ∂μ := by
    rw [← M.discountedReturn_eq_integral_occupationMeasure (deterministicPolicy f hf) μ, hret μ]
  refine ⟨ν, hflow, hval, fun ν' hν' ↦ ?_⟩
  rw [hval]
  exact hν'.weak_duality M (M.optimalValueBM_isBellmanSubsolutionBM hcost_cont hker)

/-- Unnormalized discounted occupancy linear program attainment (`14.27`) [puterman1994]. -/
theorem occupancy_linear_program_unnormalized [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ η : Measure (S × A),
      M.IsUnnormalizedDiscountedFlow μ η ∧
      ∫ p, M.cost p.1 p.2 ∂η = ∫ s, M.optimalValueBM hcost_cont hker s ∂μ ∧
      ∀ η', M.IsUnnormalizedDiscountedFlow μ η' →
        ∫ p, M.cost p.1 p.2 ∂η ≤ ∫ p, M.cost p.1 p.2 ∂η' := by
  obtain ⟨ν, hν, hval, hopt⟩ := M.occupancy_linear_program_general hcost_cont hker μ
  have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
    simp
  have hpos : (1 - (M.discount : ℝ≥0∞)) ≠ 0 :=
    (tsub_pos_of_lt M.discount_ennreal_lt_one).ne'
  have hscale_flow (ρ : Measure (S × A)) :
      (1 - (M.discount : ℝ≥0∞)) • ((1 - (M.discount : ℝ≥0∞))⁻¹ • ρ) = ρ := by
    rw [smul_smul, ENNReal.mul_inv_cancel hpos M.one_sub_discount_ennreal_ne_top, one_smul]
  have hint_unnorm (ρ : Measure (S × A)) :
      ∫ p, M.cost p.1 p.2 ∂((1 - (M.discount : ℝ≥0∞))⁻¹ • ρ) =
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ρ := by
    rw [integral_smul_measure, ENNReal.toReal_inv, hcoef, smul_eq_mul]
  let η := (1 - (M.discount : ℝ≥0∞))⁻¹ • ν
  refine ⟨η, (M.isUnnormalizedDiscountedFlow_iff_isDiscountedFlow).mpr
    (by rwa [hscale_flow ν]), ?_, fun η' hη' ↦ ?_⟩
  · rw [hint_unnorm ν, hval]
  · have hν' := (M.isUnnormalizedDiscountedFlow_iff_isDiscountedFlow).mp hη'
    have hle := hopt _ hν'
    rw [hint_unnorm ν]
    calc
      (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν
          ≤ (1 - (M.discount : ℝ))⁻¹ *
              ∫ p, M.cost p.1 p.2 ∂((1 - (M.discount : ℝ≥0∞)) • η') := hle
      _ = ∫ p, M.cost p.1 p.2 ∂η' := by
        rw [integral_smul_measure, hcoef, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ M.one_sub_discount_pos.ne', one_mul]

/-- **Strong LP duality for general discounted MDPs (`14.28`).** On an arbitrary measurable state
space `S` and Polish Standard-Borel action space `A`, both the primal discounted occupancy LP and
the dual Bellman subsolution LP attain their optima with zero duality gap [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, linear programming duality"
  (relation := generalizes)]
theorem occupancy_strong_duality_general [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ (ν : Measure (S × A)) (v : BoundedMeasurable S),
      M.IsDiscountedFlow μ ν ∧
      M.IsBellmanSubsolutionBM v ∧
      ∫ s, v s ∂μ = (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν ∧
      (∀ ν', M.IsDiscountedFlow μ ν' →
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν ≤
          (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν') ∧
      (∀ w : BoundedMeasurable S, M.IsBellmanSubsolutionBM w →
        ∫ s, w s ∂μ ≤ ∫ s, v s ∂μ) := by
  obtain ⟨ν, hν, hval, hprimal⟩ := M.occupancy_linear_program_general hcost_cont hker μ
  let v := M.optimalValueBM hcost_cont hker
  refine ⟨ν, v, hν, M.optimalValueBM_isBellmanSubsolutionBM hcost_cont hker, hval.symm, hprimal,
    fun w hw ↦ integral_mono (w.integrable μ) (v.integrable μ)
      (hw.le_optimalValueBM M hcost_cont hker)⟩

/-- **Complementary slackness characterization of primal–dual optimality (`14.28`).** A feasible
pair `(ν, v)` achieves zero duality gap (and hence joint primal–dual optimality) if and only if
the Bellman advantage `Q_v(s, a) - v(s)` vanishes `ν`-almost everywhere [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, linear programming duality"
  (relation := generalizes)]
theorem complementary_slackness_optimal {μ : Measure S} [IsProbabilityMeasure μ]
    {ν : Measure (S × A)} (hν : M.IsDiscountedFlow μ ν)
    {v : BoundedMeasurable S} (hv : M.IsBellmanSubsolutionBM v) :
    ∫ s, v s ∂μ = (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν ↔
      ∀ᵐ p ∂ν, M.actionValue v p.1 p.2 = v p.1 := by
  have := hν.isProbability
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hQ_meas : Measurable (fun p : S × A ↦ M.actionValue v p.1 p.2 - v p.1) :=
    (M.measurable_cost.add (hm_int.const_mul (M.discount : ℝ))).sub
      (v.measurable.comp measurable_fst)
  have hQ_int : Integrable (fun p : S × A ↦ M.actionValue v p.1 p.2 - v p.1) ν :=
    Integrable.of_bound hQ_meas.aestronglyMeasurable
      (M.costBound + (1 + (M.discount : ℝ)) * ‖v‖)
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using
          (abs_sub _ _).trans (by
            have h1 := M.abs_actionValue_le v p.1 p.2
            have h2 := v.abs_apply_le_norm p.1
            linarith))
  have hnonneg : 0 ≤ᵐ[ν] fun p : S × A ↦ M.actionValue v p.1 p.2 - v p.1 := by
    filter_upwards [ae_iff.mpr hν.admissible_ae] with p hp
    exact sub_nonneg.mpr (hv p.1 p.2 hp)
  have hadv := M.advantage_identity_of_balance hν.balance v
  constructor
  · intro heq
    have hmul0 :
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, (M.actionValue v p.1 p.2 - v p.1) ∂ν = 0 := by
      linarith
    have hint0 : ∫ p, (M.actionValue v p.1 p.2 - v p.1) ∂ν = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero M.one_sub_discount_pos.ne')
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hQ_int).mp hint0
    filter_upwards [hzero_ae] with p hp
    exact sub_eq_zero.mp hp
  · intro hae
    have hzero_ae : (fun p : S × A ↦ M.actionValue v p.1 p.2 - v p.1) =ᵐ[ν] 0 := by
      filter_upwards [hae] with p hp
      exact sub_eq_zero.mpr hp
    have hint0 : ∫ p, (M.actionValue v p.1 p.2 - v p.1) ∂ν = 0 := by
      rw [integral_congr_ae hzero_ae]; simp
    rw [hint0, mul_zero] at hadv
    linarith

/-- Complementary-slackness corollary: a primal–dual optimal pair `(ν, v)` satisfies global
primal optimality against all feasible flows and global dual optimality against all Bellman
subsolutions. -/
theorem optimality_of_complementary_slackness {μ : Measure S} [IsProbabilityMeasure μ]
    {ν : Measure (S × A)} (hν : M.IsDiscountedFlow μ ν)
    {v : BoundedMeasurable S} (hv : M.IsBellmanSubsolutionBM v)
    (hcs : ∀ᵐ p ∂ν, M.actionValue v p.1 p.2 = v p.1) :
    (∀ ν', M.IsDiscountedFlow μ ν' →
      (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν ≤
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν') ∧
    (∀ w : BoundedMeasurable S, M.IsBellmanSubsolutionBM w →
      ∫ s, w s ∂μ ≤ ∫ s, v s ∂μ) := by
  have heq : ∫ s, v s ∂μ = (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν :=
    (M.complementary_slackness_optimal hν hv).mpr hcs
  exact ⟨fun ν' hν' ↦ heq ▸ hν'.weak_duality M hv,
    fun w hw ↦ (hν.weak_duality M hw).trans_eq heq.symm⟩

end OptimizationDynamics.GeneralMDP
