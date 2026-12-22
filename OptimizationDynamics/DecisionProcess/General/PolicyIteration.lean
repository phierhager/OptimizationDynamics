/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.Bellman

/-!
# Exact policy evaluation and Howard policy iteration for general discounted MDPs

On an arbitrary measurable state space `S` and Polish Borel action space `A`, under bounded
Carathéodory cost and setwise continuity of the transition kernel in the action:

* **Policy evaluation (`policyOperatorBM`, `policyValueBM`)**: For any stationary randomized Markov
  kernel `κ : Kernel S A`, the Bellman evaluation operator contracts `BoundedMeasurable S`, and its
  unique fixed point `M.policyValueBM κ` satisfies `M.discountedReturn (stationaryPolicy κ) μ =
  ∫ s, M.policyValueBM κ s ∂μ` for every initial probability measure `μ`.
* **Measurable Howard policy improvement**: Given any admissible stationary randomized policy `κ`,
  measurable Berge selection (Castaing representations and Kuratowski–Ryll-Nardzewski) constructs
  a measurable deterministic admissible policy `f : S → A` greedy for `M.policyValueBM κ`. Its
  value satisfies monotone improvement `v^f ≤ v^κ` pointwise and one-step contraction
  `‖v^f - v*‖ ≤ γ ‖v^κ - v*‖`.
* **Howard policy iteration sequence**: Iterating exact evaluation and measurable greedy
  improvement from any admissible stationary randomized policy `κ₀` yields monotone nonincreasing
  values converging geometrically (`‖v_k - v*‖ ≤ γ^k ‖v_0 - v*‖`) to `M.optimalValueBM`
  in supremum norm and in expected discounted return for every initial probability measure `μ`.
  When `S` and `A` are finite, the optimal value is attained exactly after finitely many
  improvements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology
open scoped NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Exact Bellman policy-evaluation operator on `BoundedMeasurable S` for a stationary randomized
Markov kernel `κ : Kernel S A`. -/
noncomputable def policyOperatorBM (κ : Kernel S A) [IsMarkovKernel κ]
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := ∫ a, M.actionValue v s a ∂κ s
  measurable_toFun := by
    have hcost_m : Measurable (fun p : S × A ↦ M.cost p.1 p.2) := M.measurable_cost
    have htrans_m : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
    have hQ_m : StronglyMeasurable (fun p : S × A ↦ M.actionValue v p.1 p.2) :=
      (hcost_m.add (htrans_m.const_mul (M.discount : ℝ))).stronglyMeasurable
    exact (hQ_m.integral_kernel_prod_right' (κ := κ)).measurable
  exists_bound := by
    refine ⟨M.costBound + M.discount * ‖v‖, fun s ↦ ?_⟩
    have hQ_m : Measurable (fun a : A ↦ M.actionValue v s a) :=
      (M.measurable_cost.comp (measurable_const.prodMk measurable_id)).add
        ((((v.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp
            (measurable_const.prodMk measurable_id)).const_mul (M.discount : ℝ))
    have hint : Integrable (fun a : A ↦ M.actionValue v s a) (κ s) :=
      Integrable.of_bound hQ_m.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
        (Eventually.of_forall fun a ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_actionValue_le v s a)
    calc
      |∫ a, M.actionValue v s a ∂κ s|
          = ‖∫ a, M.actionValue v s a ∂κ s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖M.actionValue v s a‖ ∂κ s := norm_integral_le_integral_norm _
      _ ≤ ∫ _a, (M.costBound + M.discount * ‖v‖) ∂κ s :=
        integral_mono hint.norm (integrable_const _) fun a ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_actionValue_le v s a
      _ = M.costBound + M.discount * ‖v‖ := by simp

@[simp] theorem policyOperatorBM_apply (κ : Kernel S A) [IsMarkovKernel κ]
    (v : BoundedMeasurable S) (s : S) :
    M.policyOperatorBM κ v s = ∫ a, M.actionValue v s a ∂κ s := rfl

theorem policyOperatorBM_deterministic {f : S → A} (hf : Measurable f)
    (v : BoundedMeasurable S) (s : S) :
    M.policyOperatorBM (Kernel.deterministic f hf) v s = M.actionValue v s (f s) := by
  have hQ_sm : StronglyMeasurable (fun a : A ↦ M.actionValue v s a) :=
    ((M.measurable_cost.comp (measurable_const.prodMk measurable_id)).add
      ((((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp
          (measurable_const.prodMk measurable_id)).const_mul (M.discount : ℝ))).stronglyMeasurable
  rw [policyOperatorBM_apply, Kernel.deterministic_apply, integral_dirac' _ _ hQ_sm]

theorem integrable_actionValue_kernel (κ : Kernel S A) [IsMarkovKernel κ]
    (v : BoundedMeasurable S) (s : S) :
    Integrable (fun a : A ↦ M.actionValue v s a) (κ s) := by
  have hQ_m : Measurable (fun a : A ↦ M.actionValue v s a) :=
    (M.measurable_cost.comp (measurable_const.prodMk measurable_id)).add
      ((((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp
          (measurable_const.prodMk measurable_id)).const_mul (M.discount : ℝ))
  exact Integrable.of_bound hQ_m.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
    (Eventually.of_forall fun a ↦ by
      simpa only [Real.norm_eq_abs] using M.abs_actionValue_le v s a)

theorem policyOperatorBM_mono (κ : Kernel S A) [IsMarkovKernel κ] :
    Monotone (M.policyOperatorBM κ) := by
  intro v w hvw s
  refine integral_mono (M.integrable_actionValue_kernel κ v s)
    (M.integrable_actionValue_kernel κ w s) fun a ↦ ?_
  dsimp only [actionValue]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ M.discount_nonneg) _
  exact integral_mono (v.integrable _) (w.integrable _) hvw

/-- Exact Bellman policy evaluation is a `discount`-contraction on `BoundedMeasurable S`. -/
theorem policyOperatorBM_contracting (κ : Kernel S A) [IsMarkovKernel κ] :
    ContractingWith M.discount (M.policyOperatorBM κ) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [BoundedMeasurable.dist_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s
  rw [policyOperatorBM_apply, policyOperatorBM_apply,
    ← integral_sub (M.integrable_actionValue_kernel κ v s)
      (M.integrable_actionValue_kernel κ w s)]
  calc
    |∫ a, (M.actionValue v s a - M.actionValue w s a) ∂κ s|
        = ‖∫ a, (M.actionValue v s a - M.actionValue w s a) ∂κ s‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖M.actionValue v s a - M.actionValue w s a‖ ∂κ s :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _a, (M.discount : ℝ) * dist v w ∂κ s :=
      integral_mono
        ((M.integrable_actionValue_kernel κ v s).sub (M.integrable_actionValue_kernel κ w s)).norm
        (integrable_const _)
        fun a ↦ by
          simpa only [Real.norm_eq_abs, dist_eq_norm] using M.abs_actionValue_sub_le v w s a
    _ = (M.discount : ℝ) * dist v w := by simp

/-- Unique bounded measurable policy value constructed by Banach's fixed-point theorem. -/
noncomputable def policyValueBM (κ : Kernel S A) [IsMarkovKernel κ] : BoundedMeasurable S :=
  (M.policyOperatorBM_contracting κ).fixedPoint (M.policyOperatorBM κ)

theorem policyValueBM_fixed (κ : Kernel S A) [IsMarkovKernel κ] :
    M.policyOperatorBM κ (M.policyValueBM κ) = M.policyValueBM κ :=
  (M.policyOperatorBM_contracting κ).fixedPoint_isFixedPt

theorem policyValueBM_unique (κ : Kernel S A) [IsMarkovKernel κ] {v : BoundedMeasurable S}
    (hv : M.policyOperatorBM κ v = v) : v = M.policyValueBM κ :=
  (M.policyOperatorBM_contracting κ).fixedPoint_unique hv

/-- Exact policy-value comparison: if `T_κ v ≤ v` pointwise, then `v^κ ≤ v` pointwise. -/
theorem policyValueBM_le_of_policyOperatorBM_le (κ : Kernel S A) [IsMarkovKernel κ]
    {v : BoundedMeasurable S} (hv : M.policyOperatorBM κ v ≤ v) :
    M.policyValueBM κ ≤ v := by
  have hiter (k : ℕ) : (M.policyOperatorBM κ)^[k] v ≤ v := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (M.policyOperatorBM_mono κ ih).trans hv
  intro s
  have htend : Tendsto (fun k ↦ ((M.policyOperatorBM κ)^[k] v) s) atTop
      (𝓝 (M.policyValueBM κ s)) := by
    have h := (M.policyOperatorBM_contracting κ).tendsto_iterate_fixedPoint v
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (((M.policyOperatorBM κ)^[k] v - M.policyValueBM κ).abs_apply_le_norm s)
      (by simpa only [dist_eq_norm, policyValueBM] using hN k hk)
  exact le_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k s)

/-- `M.policyValueBM κ` equals the Ionescu–Tulcea expected discounted return for every initial
probability measure `μ`. -/
theorem discountedReturn_stationary_eq_integral_policyValueBM
    (κ : Kernel S A) [IsMarkovKernel κ] (μ : Measure S) [IsProbabilityMeasure μ] :
    M.discountedReturn (stationaryPolicy κ) μ = ∫ s, M.policyValueBM κ s ∂μ := by
  set v := M.policyValueBM κ
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hstep (n : ℕ) :
      ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ =
        M.stageCost (stationaryPolicy κ) μ n +
          M.discount * ∫ ω, v (ω (n + 1)).1
            ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ := by
    have hQ_int : Integrable (fun p : S × A ↦ M.actionValue v p.1 p.2)
        (M.jointMarginal (stationaryPolicy κ) μ n) :=
      Integrable.of_bound
        (M.measurable_cost.add (hm_int.const_mul (M.discount : ℝ))).aestronglyMeasurable
        (M.costBound + M.discount * ‖v‖)
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_actionValue_le v p.1 p.2)
    have hq_n : Integrable (fun ω : ℕ → S × A ↦ ∫ s', v s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ) :=
      Integrable.of_bound
        (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
    calc
      ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ
          = ∫ s, v s ∂M.stateMarginal (stationaryPolicy κ) μ n := by
            rw [stateMarginal,
              integral_map (φ := fun ω : ℕ → S × A ↦ (ω n).1)
                (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
                v.stronglyMeasurable.aestronglyMeasurable]
      _ = ∫ s, M.policyOperatorBM κ v s ∂M.stateMarginal (stationaryPolicy κ) μ n := by
            rw [M.policyValueBM_fixed κ]
      _ = ∫ p, M.actionValue v p.1 p.2
            ∂(M.stateMarginal (stationaryPolicy κ) μ n ⊗ₘ κ) := by
            rw [M.jointMarginal_stationary_eq_compProd] at hQ_int
            exact (Measure.integral_compProd hQ_int).symm
      _ = ∫ p, M.actionValue v p.1 p.2 ∂M.jointMarginal (stationaryPolicy κ) μ n := by
            rw [M.jointMarginal_stationary_eq_compProd]
      _ = ∫ ω, (M.cost (ω n).1 (ω n).2 + M.discount * ∫ s', v s' ∂M.transition (ω n))
            ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ := by
            rw [jointMarginal]
            exact integral_map (φ := fun ω : ℕ → S × A ↦ ω n)
              (f := fun p : S × A ↦ M.actionValue v p.1 p.2)
              (measurable_pi_apply n).aemeasurable
              (M.measurable_cost.add (hm_int.const_mul (M.discount : ℝ))).aestronglyMeasurable
      _ = M.stageCost (stationaryPolicy κ) μ n +
            M.discount * ∫ ω, v (ω (n + 1)).1
              ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ := by
            rw [integral_add (M.integrable_stageCost _ μ n) (hq_n.const_mul _),
              integral_const_mul, ← M.integral_nextState_trajectoryMeasure _ μ v n]
            rfl
  have htele (N : ℕ) :
      ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ -
        (M.discount : ℝ) ^ N *
          ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ =
        ∑ n ∈ Finset.range N,
          (M.discount : ℝ) ^ n * M.stageCost (stationaryPolicy κ) μ n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := congrArg (fun x ↦ (M.discount : ℝ) ^ N * x) (hstep N)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ =
      ∫ s, v s ∂μ := by
    conv_rhs => rw [← M.stateMarginal_zero (stationaryPolicy κ) μ]
    rw [stateMarginal,
      integral_map (φ := fun ω : ℕ → S × A ↦ (ω 0).1)
        (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable]
  have hrem_tend : Tendsto
      (fun N : ℕ ↦ (M.discount : ℝ) ^ N *
        ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
          M.discount_lt_one_real).mul_const ‖v‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    have hbd :
        |∫ ω, v (ω N).1
          ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ| ≤ ‖v‖ := by
      calc
        |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ|
            = |∫ s, v s ∂M.stateMarginal (stationaryPolicy κ) μ N| := by
              rw [stateMarginal,
                integral_map (φ := fun ω : ℕ → S × A ↦ (ω N).1)
                  (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
                  v.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖v‖ := v.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  have hRHS := (M.summable_discounted_stageCost (stationaryPolicy κ) μ).hasSum.tendsto_sum_nat
  have heq_fn :
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          (M.discount : ℝ) ^ n * M.stageCost (stationaryPolicy κ) μ n) =
        fun N : ℕ ↦ ∫ s, v s ∂μ -
          (M.discount : ℝ) ^ N *
            ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ := by
    funext N; rw [← h0]; exact (htele N).symm
  rw [heq_fn] at hRHS
  exact tendsto_nhds_unique hRHS (by simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tend)

/-- Bundled admissible stationary randomized policy for Howard policy iteration. -/
structure AdmissiblePolicyKernel (M : GeneralMDP S A) where
  /-- Stationary randomized action kernel. -/
  kernel : Kernel S A
  /-- Unit mass property at every state. -/
  isMarkov : IsMarkovKernel kernel
  /-- Support contained in `M.admissible s` at every state. -/
  admissible : M.IsAdmissibleStationary kernel

instance (p : M.AdmissiblePolicyKernel) : IsMarkovKernel p.kernel := p.isMarkov

section CaratheodoryPI

variable [BorelSpace A] [PolishSpace A]

/-- Optimality lower bound: `M.optimalValueBM ≤ M.policyValueBM κ` pointwise for every admissible
stationary randomized kernel `κ`. -/
theorem optimalValueBM_le_policyValueBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p : M.AdmissiblePolicyKernel) :
    M.optimalValueBM hcost_cont hker ≤ M.policyValueBM p.kernel := by
  set vstar := M.optimalValueBM hcost_cont hker
  have hfix : ∀ s, M.bellmanFun vstar s = vstar s := fun s ↦
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.optimalValueBM_fixed hcost_cont hker)
  have hle_op : vstar ≤ M.policyOperatorBM p.kernel vstar := by
    intro s
    have hpt : ∀ᵐ a ∂p.kernel s, vstar s ≤ M.actionValue vstar s a := by
      have hae : ∀ᵐ a ∂p.kernel s, a ∈ M.admissible s := by
        rw [ae_iff]
        have hcomp : {a : A | a ∉ M.admissible s} = (M.admissible s)ᶜ := rfl
        rw [hcomp, measure_compl (M.isCompact_admissible s).isClosed.measurableSet
          (measure_ne_top _ _), measure_univ, p.admissible s, tsub_self]
      filter_upwards [hae] with a ha
      rw [← hfix s]
      exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
        (M.continuous_actionValue_right hcost_cont hker vstar s).continuousOn).bddBelow
        ⟨a, ha, rfl⟩
    calc
      vstar s = ∫ _a, vstar s ∂p.kernel s := by simp
      _ ≤ ∫ a, M.actionValue vstar s a ∂p.kernel s :=
        integral_mono_ae (integrable_const _) (M.integrable_actionValue_kernel p.kernel vstar s) hpt
  have hiter (k : ℕ) : vstar ≤ (M.policyOperatorBM p.kernel)^[k] vstar := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact hle_op.trans (M.policyOperatorBM_mono p.kernel ih)
  intro s
  have htend : Tendsto (fun k ↦ ((M.policyOperatorBM p.kernel)^[k] vstar) s) atTop
      (𝓝 (M.policyValueBM p.kernel s)) := by
    have h := (M.policyOperatorBM_contracting p.kernel).tendsto_iterate_fixedPoint vstar
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt
      (((M.policyOperatorBM p.kernel)^[k] vstar - M.policyValueBM p.kernel).abs_apply_le_norm s)
      (by simpa only [dist_eq_norm, policyValueBM] using hN k hk)
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k s)

/-- Measurable Howard policy improvement: given any admissible stationary randomized policy `p`,
measurable Berge selection constructs a measurable deterministic admissible policy `f : S → A`
attaining `M.bellmanOperatorBM (M.policyValueBM p.kernel)` pointwise. -/
theorem exists_measurable_improvement (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p : M.AdmissiblePolicyKernel) :
    ∃ (f : S → A) (_hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.actionValue (M.policyValueBM p.kernel) s (f s) =
        M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) s) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (M.actionValue_measurable_left (M.policyValueBM p.kernel))
    (M.continuous_actionValue_right hcost_cont hker (M.policyValueBM p.kernel))
  exact ⟨f, hf, fun s ↦ (hmin s).1, fun s ↦ (hmin s).2⟩

/-- One step of measurable Howard policy improvement. -/
noncomputable def improvePolicyBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p : M.AdmissiblePolicyKernel) :
    M.AdmissiblePolicyKernel :=
  let h := M.exists_measurable_improvement hcost_cont hker p
  let f := h.choose
  let hf := h.choose_spec.choose
  let hmem := h.choose_spec.choose_spec.1
  { kernel := Kernel.deterministic f hf
    isMarkov := inferInstance
    admissible := fun s ↦ by
      rw [Kernel.deterministic_apply,
        Measure.dirac_apply' _ (M.isCompact_admissible s).isClosed.measurableSet]
      exact Set.indicator_of_mem (hmem s) 1 }

/-- The improved policy achieves the Bellman optimality operator applied to the previous value. -/
theorem policyOperatorBM_improvePolicyBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p : M.AdmissiblePolicyKernel) :
    M.policyOperatorBM (M.improvePolicyBM hcost_cont hker p).kernel (M.policyValueBM p.kernel) =
      M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) := by
  ext s
  have hspec := (M.exists_measurable_improvement hcost_cont hker p).choose_spec.choose_spec.2
  dsimp only [improvePolicyBM]
  rw [M.policyOperatorBM_deterministic]
  exact hspec s

/-- **Monotone Howard policy improvement:** `v^{improve(p)} ≤ v^p` pointwise. -/
theorem policyValueBM_improvePolicyBM_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p : M.AdmissiblePolicyKernel) :
    M.policyValueBM (M.improvePolicyBM hcost_cont hker p).kernel ≤ M.policyValueBM p.kernel := by
  refine M.policyValueBM_le_of_policyOperatorBM_le _ ?_
  rw [M.policyOperatorBM_improvePolicyBM hcost_cont hker p]
  intro s
  have hbell_le :
      M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) s ≤
        ∫ a, M.actionValue (M.policyValueBM p.kernel) s a ∂p.kernel s := by
    have hpt : ∀ᵐ a ∂p.kernel s,
        M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) s ≤
          M.actionValue (M.policyValueBM p.kernel) s a := by
      have hae : ∀ᵐ a ∂p.kernel s, a ∈ M.admissible s := by
        rw [ae_iff]
        have hcomp : {a : A | a ∉ M.admissible s} = (M.admissible s)ᶜ := rfl
        rw [hcomp, measure_compl (M.isCompact_admissible s).isClosed.measurableSet
          (measure_ne_top _ _), measure_univ, p.admissible s, tsub_self]
      filter_upwards [hae] with a ha
      exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
        (M.continuous_actionValue_right hcost_cont hker
          (M.policyValueBM p.kernel) s).continuousOn).bddBelow
        ⟨a, ha, rfl⟩
    calc
      M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) s
          = ∫ _a, M.bellmanOperatorBM hcost_cont hker
              (M.policyValueBM p.kernel) s ∂p.kernel s := by
            simp
      _ ≤ ∫ a, M.actionValue (M.policyValueBM p.kernel) s a ∂p.kernel s :=
        integral_mono_ae (integrable_const _) (M.integrable_actionValue_kernel p.kernel _ s) hpt
  have hfix : ∫ a, M.actionValue (M.policyValueBM p.kernel) s a ∂p.kernel s =
      M.policyValueBM p.kernel s :=
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.policyValueBM_fixed p.kernel)
  exact hbell_le.trans_eq hfix

/-- **One-step Bellman improvement:** `v^{improve(p)} ≤ T v^p` pointwise. -/
theorem policyValueBM_improvePolicyBM_le_bellman (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p : M.AdmissiblePolicyKernel) :
    M.policyValueBM (M.improvePolicyBM hcost_cont hker p).kernel ≤
      M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) := by
  have hle_prev := M.policyValueBM_improvePolicyBM_le hcost_cont hker p
  intro s
  have h1 := congrArg (fun g : BoundedMeasurable S ↦ g s)
    (M.policyValueBM_fixed (M.improvePolicyBM hcost_cont hker p).kernel)
  have h2 := M.policyOperatorBM_mono (M.improvePolicyBM hcost_cont hker p).kernel hle_prev s
  have h3 := congrArg (fun g : BoundedMeasurable S ↦ g s)
    (M.policyOperatorBM_improvePolicyBM hcost_cont hker p)
  exact h1.symm.le.trans (h2.trans_eq h3)

/-- Exact Howard policy iteration sequence on `GeneralMDP S A`. -/
noncomputable def policyIterationBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p₀ : M.AdmissiblePolicyKernel) (k : ℕ) :
    M.AdmissiblePolicyKernel :=
  (M.improvePolicyBM hcost_cont hker)^[k] p₀

/-- Monotone improvement along the entire Howard policy iteration sequence. -/
theorem policyIterationBM_antitone (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p₀ : M.AdmissiblePolicyKernel) (k : ℕ) :
    M.policyValueBM (M.policyIterationBM hcost_cont hker p₀ (k + 1)).kernel ≤
      M.policyValueBM (M.policyIterationBM hcost_cont hker p₀ k).kernel := by
  simpa only [policyIterationBM, iterate_succ_apply'] using
    M.policyValueBM_improvePolicyBM_le hcost_cont hker (M.policyIterationBM hcost_cont hker p₀ k)

/-- One-step optimal-value error contraction for Howard policy improvement on `GeneralMDP S A`
[puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.4.6" (relation := generalizes)]
theorem policyIterationBM_one_step_error_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p : M.AdmissiblePolicyKernel) :
    ‖M.policyValueBM (M.improvePolicyBM hcost_cont hker p).kernel -
        M.optimalValueBM hcost_cont hker‖ ≤
      M.discount * ‖M.policyValueBM p.kernel - M.optimalValueBM hcost_cont hker‖ := by
  refine (BoundedMeasurable.norm_le_iff
    (mul_nonneg M.discount_nonneg (norm_nonneg _))).mpr fun s ↦ ?_
  have hge := M.optimalValueBM_le_policyValueBM hcost_cont hker
    (M.improvePolicyBM hcost_cont hker p) s
  rw [BoundedMeasurable.sub_apply, abs_of_nonneg (sub_nonneg.mpr hge)]
  have hle_bell := M.policyValueBM_improvePolicyBM_le_bellman hcost_cont hker p s
  have hfix : M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker) s =
      M.optimalValueBM hcost_cont hker s :=
    congrArg (fun g : BoundedMeasurable S ↦ g s) (M.optimalValueBM_fixed hcost_cont hker)
  calc
    M.policyValueBM (M.improvePolicyBM hcost_cont hker p).kernel s -
        M.optimalValueBM hcost_cont hker s
        ≤ M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) s -
            M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker) s := by
          rw [hfix]; exact sub_le_sub_right hle_bell _
    _ ≤ |M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) s -
            M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker) s| :=
      le_abs_self _
    _ ≤ ‖M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) -
            M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker)‖ :=
      (M.bellmanOperatorBM hcost_cont hker (M.policyValueBM p.kernel) -
        M.bellmanOperatorBM hcost_cont hker (M.optimalValueBM hcost_cont hker)).abs_apply_le_norm s
    _ ≤ M.discount * ‖M.policyValueBM p.kernel - M.optimalValueBM hcost_cont hker‖ := by
      simpa only [dist_eq_norm] using
        (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul
          (M.policyValueBM p.kernel) (M.optimalValueBM hcost_cont hker)

/-- Geometric supremum-norm error bound for Howard policy iteration on arbitrary measurable state
spaces and Polish Borel action spaces [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.4.6" (relation := generalizes)]
theorem policyIterationBM_error_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p₀ : M.AdmissiblePolicyKernel) (k : ℕ) :
    ‖M.policyValueBM (M.policyIterationBM hcost_cont hker p₀ k).kernel -
        M.optimalValueBM hcost_cont hker‖ ≤
      (M.discount : ℝ) ^ k *
        ‖M.policyValueBM p₀.kernel - M.optimalValueBM hcost_cont hker‖ := by
  induction k with
  | zero => simp [policyIterationBM]
  | succ k ih =>
    calc
      ‖M.policyValueBM (M.policyIterationBM hcost_cont hker p₀ (k + 1)).kernel -
          M.optimalValueBM hcost_cont hker‖
          ≤ M.discount * ‖M.policyValueBM (M.policyIterationBM hcost_cont hker p₀ k).kernel -
              M.optimalValueBM hcost_cont hker‖ := by
            simpa only [policyIterationBM, iterate_succ_apply'] using
              M.policyIterationBM_one_step_error_le hcost_cont hker
                (M.policyIterationBM hcost_cont hker p₀ k)
      _ ≤ M.discount * ((M.discount : ℝ) ^ k *
            ‖M.policyValueBM p₀.kernel - M.optimalValueBM hcost_cont hker‖) :=
        mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = (M.discount : ℝ) ^ (k + 1) *
            ‖M.policyValueBM p₀.kernel - M.optimalValueBM hcost_cont hker‖ := by ring

/-- Exact Howard policy iteration converges in supremum norm on `BoundedMeasurable S` to
`M.optimalValueBM` from any admissible stationary randomized initial policy [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.4.6" (relation := generalizes)]
theorem policyIterationBM_last_iterate_convergence (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p₀ : M.AdmissiblePolicyKernel) :
    Tendsto (fun k ↦ M.policyValueBM (M.policyIterationBM hcost_cont hker p₀ k).kernel) atTop
      (𝓝 (M.optimalValueBM hcost_cont hker)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Tendsto (fun k : ℕ ↦ (M.discount : ℝ) ^ k *
      ‖M.policyValueBM p₀.kernel - M.optimalValueBM hcost_cont hker‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
        M.discount_lt_one_real).mul_const _
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hbd := M.policyIterationBM_error_le hcost_cont hker p₀ k
  have hlt : (M.discount : ℝ) ^ k *
      ‖M.policyValueBM p₀.kernel - M.optimalValueBM hcost_cont hker‖ < ε := by
    have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (pow_nonneg M.discount_nonneg k) (norm_nonneg _))] at this
    exact this
  exact lt_of_le_of_lt hbd hlt

/-- **Finite termination of exact Howard policy iteration** when both state and action spaces are
finite [puterman1994]. Every improved policy `k ≥ 1` is deterministic (`S → A`), so only
finitely many values can occur. -/
@[main_result, cite puterman1994 "Theorem 6.4.2" (relation := generalizes)]
theorem policyIterationBM_finite_optimality [Finite S] [Finite A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (p₀ : M.AdmissiblePolicyKernel) :
    ∃ N : ℕ, ∀ k ≥ N,
      M.policyValueBM (M.policyIterationBM hcost_cont hker p₀ k).kernel =
        M.optimalValueBM hcost_cont hker := by
  classical
  let detVal : {f : S → A // Measurable f} → BoundedMeasurable S :=
    fun f ↦ M.policyValueBM (Kernel.deterministic f.1 f.2)
  let F : Set (BoundedMeasurable S) := Set.range detVal
  have hF : F.Finite := Set.finite_range detVal
  have hclosed : IsClosed (F \ {M.optimalValueBM hcost_cont hker}) :=
    hF.sdiff.isClosed
  have hopen : (F \ {M.optimalValueBM hcost_cont hker})ᶜ ∈
      𝓝 (M.optimalValueBM hcost_cont hker) :=
    hclosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((M.policyIterationBM_last_iterate_convergence hcost_cont hker p₀) hopen)
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hmemF : M.policyValueBM (M.policyIterationBM hcost_cont hker p₀ (m + 1)).kernel ∈ F := by
    let h := M.exists_measurable_improvement hcost_cont hker
      (M.policyIterationBM hcost_cont hker p₀ m)
    refine ⟨⟨h.choose, h.choose_spec.choose⟩, ?_⟩
    exact congrArg (fun p : M.AdmissiblePolicyKernel ↦ M.policyValueBM p.kernel)
      (Function.iterate_succ_apply' (M.improvePolicyBM hcost_cont hker) m p₀).symm
  by_contra hne
  exact (hN (m + 1) (by omega)) ⟨hmemF, by simpa only [Set.mem_singleton_iff] using hne⟩

end CaratheodoryPI

end OptimizationDynamics.GeneralMDP
