/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Kernel.WithDensity
public import OptimizationDynamics.DecisionProcess.General.PerformanceDifference
import Mathlib.Tactic.Positivity.Finset

/-!
# General-state policy gradient domination (`15.18`)

This module establishes global policy-gradient domination (Łojasiewicz / distribution-mismatch)
bounds for general measurable-state MDPs `GeneralMDP S A`, extending the finite tabular coverage
results in `OptimizationDynamics.DecisionProcess.Finite.PolicyGradientDomination` to arbitrary
measurable state spaces, arbitrary
action spaces, and Hilbert-space compatible function approximation (`[agarwal2021]`):

1. **Concentrability / distribution-mismatch domination:**
   From the general performance difference lemma, any density-ratio bound `ν_S^{κ*} ≤ C • ν_S^κ`
   bounds the global suboptimality gap `V^κ(μ) - V^{κ*}(μ)` by `C / (1 - γ)` times the on-policy
   positive advantage gap (or Bellman residual `v^κ - T v^κ`).
2. **Hilbert-space compatible function-approximation domination:**
   On an arbitrary real Hilbert space `H` with feature map `φ : S × A → H` and compatible linear
   approximator `w* ∈ H`, Cauchy–Schwarz yields exact transfer-error domination bounds under both
   comparator-distribution (`ν^{κ*}`) and on-policy (`ν^κ`) approximation error.
3. **Tabular-in-action softmax gradient domination on arbitrary measurable `S`:**
   For softmax policies `π_θ(a | s) ∝ exp(θ s a)` over a finite action space `A` and arbitrary
   measurable state space `S` with action probability floor `c > 0` and state-occupancy coverage
   `ν_S^{κ*} ≤ C • ν_S^{π_θ}`, the global suboptimality gap is controlled by the weighted softmax
   score gradient `π_θ(a | s) * A^{π_θ}(s, a)` (and the Euclidean gradient norm on finite `S`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Part 1: Distribution-mismatch & concentrability domination -/

/-- **General-state advantage domination under state concentrability (`[agarwal2021]`).**
For any two stationary Markov policies `κ, κ'` and initial probability measure `μ`, if the
comparator state occupancy satisfies `ν_S^{κ'} ≤ C • ν_S^κ` (for `C ≥ 0`), then
`V^κ(μ) - V^{κ'}(μ) ≤ (C / (1 - γ)) * ∫ s, max 0 (-∫ a, A^κ(s, a) ∂κ'(s)) ∂ν_S^κ(s)`.
This differs from [agarwal2021] by using cost minimization, arbitrary measurable state and action
spaces, and an ENNReal measure inequality for the density-ratio bound. -/
@[main_result, cite agarwal2021 "Lemma 4.1, distribution mismatch" (relation := adapted)]
theorem policyValue_sub_le_advantage_concentrability
    (κ κ' : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (μ : Measure S) [IsProbabilityMeasure μ] {C : ℝ≥0}
    (hconc : M.stateOccupationMeasure (stationaryPolicy κ') μ ≤
      (C : ℝ≥0∞) • M.stateOccupationMeasure (stationaryPolicy κ) μ) :
    M.discountedReturn (stationaryPolicy κ) μ - M.discountedReturn (stationaryPolicy κ') μ ≤
      ((C : ℝ) / (1 - (M.discount : ℝ))) *
        ∫ s, max 0 (-∫ a, M.policyAdvantageBM κ s a ∂κ' s)
          ∂M.stateOccupationMeasure (stationaryPolicy κ) μ := by
  let ν := M.stateOccupationMeasure (stationaryPolicy κ) μ
  let ν' := M.stateOccupationMeasure (stationaryPolicy κ') μ
  let g : S → ℝ := fun s ↦ max 0 (-∫ a, M.policyAdvantageBM κ s a ∂κ' s)
  have hg_m : Measurable g :=
    measurable_const.max
      (((M.measurable_policyAdvantageBM κ).stronglyMeasurable.integral_kernel_prod_right'
        (κ := κ')).measurable.neg)
  have hg_nn (s : S) : 0 ≤ g s := le_max_left _ _
  have hB : 0 ≤ M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖ :=
    add_nonneg M.costBound_nonneg
      (mul_nonneg (by linarith [M.discount_nonneg]) (norm_nonneg _))
  have hg_bd (s : S) : |g s| ≤ M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖ := by
    rw [abs_of_nonneg (hg_nn s)]
    refine max_le hB ?_
    have hi : Integrable (fun a ↦ M.policyAdvantageBM κ s a) (κ' s) :=
      Integrable.of_bound ((M.measurable_policyAdvantageBM κ).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖)
        (Eventually.of_forall fun a ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ s a)
    calc -∫ a, M.policyAdvantageBM κ s a ∂κ' s
        ≤ |∫ a, M.policyAdvantageBM κ s a ∂κ' s| := neg_le_abs _
      _ = ‖∫ a, M.policyAdvantageBM κ s a ∂κ' s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖M.policyAdvantageBM κ s a‖ ∂κ' s := norm_integral_le_integral_norm _
      _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖) ∂κ' s :=
          integral_mono hi.norm (integrable_const _)
            (fun a ↦ by simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ s a)
      _ = M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖ := by simp
  have hdiff : M.discountedReturn (stationaryPolicy κ) μ -
      M.discountedReturn (stationaryPolicy κ') μ =
      (1 - (M.discount : ℝ))⁻¹ * ∫ s, (-∫ a, M.policyAdvantageBM κ s a ∂κ' s) ∂ν' := by
    rw [integral_neg, mul_neg, ← M.performance_difference_stationary κ κ' μ]
    ring
  have hle_pos : ∫ s, (-∫ a, M.policyAdvantageBM κ s a ∂κ' s) ∂ν' ≤ ∫ s, g s ∂ν' :=
    integral_mono
      (Integrable.of_bound
        (((M.measurable_policyAdvantageBM κ).stronglyMeasurable.integral_kernel_prod_right'
          (κ := κ')).measurable.neg).aestronglyMeasurable
        (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_neg]
          have hi : Integrable (fun a ↦ M.policyAdvantageBM κ s a) (κ' s) :=
            Integrable.of_bound ((M.measurable_policyAdvantageBM κ).comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖)
              (Eventually.of_forall fun a ↦ by
                simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ s a)
          calc |∫ a, M.policyAdvantageBM κ s a ∂κ' s|
              = ‖∫ a, M.policyAdvantageBM κ s a ∂κ' s‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ a, ‖M.policyAdvantageBM κ s a‖ ∂κ' s := norm_integral_le_integral_norm _
            _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖) ∂κ' s :=
                integral_mono hi.norm (integrable_const _)
                  (fun a ↦ by
                    simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ s a)
            _ = _ := by simp))
      (Integrable.of_bound hg_m.aestronglyMeasurable _
        (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hg_bd s))
      (fun s ↦ le_max_right _ _)
  have hle_conc : ∫ s, g s ∂ν' ≤ (C : ℝ) * ∫ s, g s ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_m.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_m.aestronglyMeasurable]
    have hfin : ∫⁻ s, ENNReal.ofReal (g s) ∂((C : ℝ≥0∞) • ν) ≠ ⊤ := by
      rw [lintegral_smul_measure]
      have hν_fin : ∫⁻ s, ENNReal.ofReal (g s) ∂ν < ⊤ :=
        (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal
          (by simpa only [abs_of_nonneg (hg_nn s)] using hg_bd s)).trans_lt
          (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hν_fin.ne
    have hmono := lintegral_mono' hconc le_rfl (f := fun s ↦ ENNReal.ofReal (g s))
    refine (ENNReal.toReal_mono hfin hmono).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul]
    simp
  rw [hdiff, div_eq_inv_mul, mul_assoc]
  calc (1 - (M.discount : ℝ))⁻¹ * ∫ s, (-∫ a, M.policyAdvantageBM κ s a ∂κ' s) ∂ν'
      ≤ (1 - (M.discount : ℝ))⁻¹ * ∫ s, g s ∂ν' :=
        mul_le_mul_of_nonneg_left hle_pos (inv_nonneg.mpr M.one_sub_discount_pos.le)
    _ ≤ (1 - (M.discount : ℝ))⁻¹ * ((C : ℝ) * ∫ s, g s ∂ν) :=
        mul_le_mul_of_nonneg_left hle_conc (inv_nonneg.mpr M.one_sub_discount_pos.le)
    _ = (1 - (M.discount : ℝ))⁻¹ * ((C : ℝ) * ∫ s, g s ∂ν) := rfl

/-- **General-state Bellman-residual domination under state concentrability (`[agarwal2021]`).**
When `M.cost s` is continuous in `a` and `M.transition` is setwise continuous in `a`, the global
suboptimality `V^κ(μ) - V*(μ)` is bounded by `C / (1 - γ)` times the `ν_S^κ`-expected Bellman
residual `v^κ(s) - (T v^κ)(s)`. This differs from [agarwal2021] by holding on arbitrary measurable
state spaces and compact Polish action spaces via the Bellman operator `M.bellmanFun`. -/
@[main_result, cite agarwal2021 "Lemma 4.1, Bellman-residual domination" (relation := adapted)]
theorem policyValue_sub_optimal_le_bellman_residual [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (κ : Kernel S A) [IsMarkovKernel κ]
    (hκ_adm : M.IsAdmissibleStationary κ)
    (κstar : Kernel S A) [IsMarkovKernel κstar]
    (hκstar_adm : M.IsAdmissibleStationary κstar)
    (μ : Measure S) [IsProbabilityMeasure μ] {C : ℝ≥0}
    (hconc : M.stateOccupationMeasure (stationaryPolicy κstar) μ ≤
      (C : ℝ≥0∞) • M.stateOccupationMeasure (stationaryPolicy κ) μ) :
    M.discountedReturn (stationaryPolicy κ) μ - M.discountedReturn (stationaryPolicy κstar) μ ≤
      ((C : ℝ) / (1 - (M.discount : ℝ))) *
        ∫ s, (M.policyValueBM κ s - M.bellmanFun (M.policyValueBM κ) s)
          ∂M.stateOccupationMeasure (stationaryPolicy κ) μ := by
  have h1 := M.policyValue_sub_le_advantage_concentrability κ κstar μ hconc
  refine h1.trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg C.coe_nonneg M.one_sub_discount_pos.le))
  set v := M.policyValueBM κ
  let ν := M.stateOccupationMeasure (stationaryPolicy κ) μ
  have hT_bm : Measurable (fun s : S ↦ M.bellmanFun v s) :=
    (M.bellmanOperatorBM hcost_cont hker v).measurable
  have hres_nn (s : S) : 0 ≤ v s - M.bellmanFun v s := by
    have hfix : ∫ a, M.actionValue v s a ∂κ s = v s :=
      congrArg (fun g : BoundedMeasurable S ↦ g s) (M.policyValueBM_fixed κ)
    have hle : M.bellmanFun v s ≤ ∫ a, M.actionValue v s a ∂κ s := by
      have hae : ∀ᵐ a ∂κ s, M.bellmanFun v s ≤ M.actionValue v s a := by
        filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff
            (M.isCompact_admissible s).isClosed.measurableSet).mpr (hκ_adm s))] with a ha
        exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
          (M.continuous_actionValue_right hcost_cont hker v s).continuousOn).bddBelow
          ⟨a, ha, rfl⟩
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono_ae (integrable_const (M.bellmanFun v s))
          (M.integrable_actionValue_kernel κ v s) hae
    linarith
  have hpt (s : S) :
      max 0 (-∫ a, M.policyAdvantageBM κ s a ∂κstar s) ≤ v s - M.bellmanFun v s := by
    refine max_le (hres_nn s) ?_
    have hi : Integrable (fun a ↦ M.policyAdvantageBM κ s a) (κstar s) :=
      Integrable.of_bound ((M.measurable_policyAdvantageBM κ).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (M.costBound + (1 + (M.discount : ℝ)) * ‖v‖)
        (Eventually.of_forall fun a ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ s a)
    have hneg_ae : ∀ᵐ a ∂κstar s, -M.policyAdvantageBM κ s a ≤ v s - M.bellmanFun v s := by
      filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff
          (M.isCompact_admissible s).isClosed.measurableSet).mpr (hκstar_adm s))] with a ha
      have hle : M.bellmanFun v s ≤ M.actionValue v s a :=
        csInf_le ((M.isCompact_admissible s).image_of_continuousOn
          (M.continuous_actionValue_right hcost_cont hker v s).continuousOn).bddBelow
          ⟨a, ha, rfl⟩
      dsimp only [policyAdvantageBM]
      linarith
    calc -∫ a, M.policyAdvantageBM κ s a ∂κstar s
        = ∫ a, (-M.policyAdvantageBM κ s a) ∂κstar s := (integral_neg _).symm
      _ ≤ ∫ _a, (v s - M.bellmanFun v s) ∂κstar s :=
          integral_mono_ae hi.neg (integrable_const _) hneg_ae
      _ = v s - M.bellmanFun v s := by simp
  have hbd_res : Integrable (fun s ↦ v s - M.bellmanFun v s) ν :=
    (v - M.bellmanOperatorBM hcost_cont hker v).integrable ν
  have hbd_lhs : Integrable (fun s ↦ max 0 (-∫ a, M.policyAdvantageBM κ s a ∂κstar s)) ν :=
    Integrable.of_bound
      (measurable_const.max
        (((M.measurable_policyAdvantageBM κ).stronglyMeasurable.integral_kernel_prod_right'
          (κ := κstar)).measurable.neg)).aestronglyMeasurable
      (‖v‖ + (M.costBound + (1 + (M.discount : ℝ)) * ‖v‖))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        have hBnn : 0 ≤ M.costBound + (1 + (M.discount : ℝ)) * ‖v‖ :=
          add_nonneg M.costBound_nonneg
            (mul_nonneg (by linarith [M.discount_nonneg]) (norm_nonneg v))
        refine max_le (add_nonneg (norm_nonneg v) hBnn) ?_
        have hi : Integrable (fun a ↦ M.policyAdvantageBM κ s a) (κstar s) :=
          Integrable.of_bound ((M.measurable_policyAdvantageBM κ).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (M.costBound + (1 + (M.discount : ℝ)) * ‖v‖)
            (Eventually.of_forall fun a ↦ by
              simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ s a)
        calc -∫ a, M.policyAdvantageBM κ s a ∂κstar s
            ≤ |∫ a, M.policyAdvantageBM κ s a ∂κstar s| := neg_le_abs _
          _ = ‖∫ a, M.policyAdvantageBM κ s a ∂κstar s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.policyAdvantageBM κ s a‖ ∂κstar s := norm_integral_le_integral_norm _
          _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖v‖) ∂κstar s :=
              integral_mono hi.norm (integrable_const _)
                (fun a ↦ by simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ s a)
          _ ≤ _ := by simp [norm_nonneg])
  exact integral_mono hbd_lhs hbd_res hpt

/-! ### Part 2: Hilbert-space compatible function-approximation domination (`15.18`) -/

/-- **Compatible function-approximation transfer-error domination (`[agarwal2021]`).**
On an arbitrary measurable state space `S`, measurable action space `A`, and real Hilbert space `H`
with feature map `φ : S × A → H` and linear approximator `w* ∈ H`:
given a comparator policy `κ*`, the suboptimality gap is bounded by the `ν^{κ*}` transfer error
plus the comparator-weighted linear prediction:
`V^κ(μ) - V^{κ*}(μ) ≤ (1 - γ)⁻¹ * (√(∫ (A^κ(p) - ⟪w*, φ(p)⟫)² dν^{κ*}) + ∫ (-⟪w*, φ(p)⟫) dν^{κ*})`.
This differs from [agarwal2021] by using cost minimization on arbitrary measurable spaces and
arbitrary real Hilbert parameter spaces. -/
@[main_result, cite agarwal2021 "Lemma 6.2, compatible FA transfer error" (relation := adapted)]
theorem compatible_fa_transfer_error_domination
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ κstar : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κstar]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (φ : S × A → H) (wstar : H)
    (hφ_int : Integrable (fun p : S × A ↦ ⟪wstar, φ p⟫)
      (M.occupationMeasure (stationaryPolicy κstar) μ))
    (herr_mem : MemLp (fun p : S × A ↦ M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫) 2
      (M.occupationMeasure (stationaryPolicy κstar) μ)) :
    M.discountedReturn (stationaryPolicy κ) μ - M.discountedReturn (stationaryPolicy κstar) μ ≤
      (1 - (M.discount : ℝ))⁻¹ *
        (Real.sqrt (∫ p, (M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫) ^ 2
            ∂M.occupationMeasure (stationaryPolicy κstar) μ) +
          ∫ p, (-⟪wstar, φ p⟫) ∂M.occupationMeasure (stationaryPolicy κstar) μ) := by
  let ν := M.occupationMeasure (stationaryPolicy κstar) μ
  let err : S × A → ℝ := fun p ↦ M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫
  have hA_int : Integrable (fun p : S × A ↦ M.policyAdvantageBM κ p.1 p.2) ν :=
    M.integrable_policyAdvantageBM κ ν
  have herr_int : Integrable err ν := hA_int.sub hφ_int
  have hsq_int : Integrable (fun p ↦ (err p) ^ 2) ν := herr_mem.integrable_sq
  have hcs : |∫ p, err p ∂ν| ≤ Real.sqrt (∫ p, (err p) ^ 2 ∂ν) := by
    have herr_abs : MemLp (fun p ↦ |err p|) (ENNReal.ofReal 2) ν := by
      rw [ENNReal.ofReal_ofNat]; exact herr_mem.abs
    have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Eventually.of_forall fun p ↦ abs_nonneg (err p))
      (Eventually.of_forall fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      herr_abs (memLp_const 1)
    have hle : |∫ p, err p ∂ν| ≤ ∫ p, |err p| * 1 ∂ν := by
      simpa only [mul_one, Real.norm_eq_abs] using norm_integral_le_integral_norm err (μ := ν)
    refine hle.trans (hmul.trans_eq ?_)
    have h1 : (∫ _p, (1 : ℝ) ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) = 1 := by simp
    rw [h1, mul_one, ← Real.sqrt_eq_rpow]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun p ↦ by simp [sq_abs])
  have hdecomp : M.discountedReturn (stationaryPolicy κ) μ -
      M.discountedReturn (stationaryPolicy κstar) μ =
      (1 - (M.discount : ℝ))⁻¹ * (∫ p, (-err p) ∂ν + ∫ p, (-⟪wstar, φ p⟫) ∂ν) := by
    rw [show (∫ p, (-err p) ∂ν + ∫ p, (-⟪wstar, φ p⟫) ∂ν) =
        ∫ p, (-err p + -⟪wstar, φ p⟫) ∂ν from (integral_add herr_int.neg hφ_int.neg).symm]
    have hfun : (fun p : S × A ↦ -err p + -⟪wstar, φ p⟫) =
        fun p ↦ -M.policyAdvantageBM κ p.1 p.2 := by
      ext p; dsimp only [err]; ring
    rw [hfun, integral_neg, mul_neg,
      ← M.performance_difference_history (stationaryPolicy κstar) κ μ]
    ring
  rw [hdecomp]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr M.one_sub_discount_pos.le)
  have hneg : ∫ p, (-err p) ∂ν ≤ Real.sqrt (∫ p, (err p) ^ 2 ∂ν) := by
    rw [integral_neg]; exact (neg_le_abs _).trans hcs
  linarith

/-- **Compatible FA domination from on-policy approximation error and concentrability
(`[agarwal2021]`).** If `ν^{κ*} ≤ C • ν^κ` and the on-policy compatible regression error satisfies
`∫ (A^κ - ⟪w*, φ⟫)² dν^κ ≤ ε_app`, then
`V^κ(μ) - V^{κ*}(μ) ≤ (1 - γ)⁻¹ * (√(C * ε_app) + ∫ (-⟪w*, φ⟫) dν^{κ*})`.
This differs from [agarwal2021] by using cost minimization on arbitrary measurable state/action
spaces and Hilbert parameter spaces. -/
@[main_result, cite agarwal2021 "Theorem 6.1, compatible FA with concentrability"
  (relation := adapted)]
theorem compatible_fa_concentrability_domination
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ κstar : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κstar]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (φ : S × A → H) (wstar : H) {C : ℝ≥0} {ε_app : ℝ}
    (hconc : M.occupationMeasure (stationaryPolicy κstar) μ ≤
      (C : ℝ≥0∞) • M.occupationMeasure (stationaryPolicy κ) μ)
    (hφ_int : Integrable (fun p : S × A ↦ ⟪wstar, φ p⟫)
      (M.occupationMeasure (stationaryPolicy κstar) μ))
    (herr_mem_star : MemLp (fun p : S × A ↦ M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫) 2
      (M.occupationMeasure (stationaryPolicy κstar) μ))
    (herr_mem_on : MemLp (fun p : S × A ↦ M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫) 2
      (M.occupationMeasure (stationaryPolicy κ) μ))
    (hε : ∫ p, (M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫) ^ 2
      ∂M.occupationMeasure (stationaryPolicy κ) μ ≤ ε_app) :
    M.discountedReturn (stationaryPolicy κ) μ - M.discountedReturn (stationaryPolicy κstar) μ ≤
      (1 - (M.discount : ℝ))⁻¹ *
        (Real.sqrt ((C : ℝ) * ε_app) +
          ∫ p, (-⟪wstar, φ p⟫) ∂M.occupationMeasure (stationaryPolicy κstar) μ) := by
  refine (M.compatible_fa_transfer_error_domination κ κstar μ φ wstar hφ_int
    herr_mem_star).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_left (Real.sqrt_le_sqrt ?_) _)
    (inv_nonneg.mpr M.one_sub_discount_pos.le)
  let errSq : S × A → ℝ := fun p ↦ (M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫) ^ 2
  have hsq_on : Integrable errSq (M.occupationMeasure (stationaryPolicy κ) μ) :=
    herr_mem_on.integrable_sq
  have hsq_star : Integrable errSq (M.occupationMeasure (stationaryPolicy κstar) μ) :=
    herr_mem_star.integrable_sq
  have hle_c : ∫ p, errSq p ∂M.occupationMeasure (stationaryPolicy κstar) μ ≤
      (C : ℝ) * ∫ p, errSq p ∂M.occupationMeasure (stationaryPolicy κ) μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦ sq_nonneg _)
        hsq_star.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦ sq_nonneg _)
        hsq_on.aestronglyMeasurable]
    have hfin_on : ∫⁻ p, ENNReal.ofReal (errSq p)
        ∂M.occupationMeasure (stationaryPolicy κ) μ ≠ ⊤ := by
      have h := hsq_on.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p ↦ sq_nonneg _)] at h
      exact h.ne
    have hmono := lintegral_mono' hconc le_rfl (f := fun p ↦ ENNReal.ofReal (errSq p))
    refine (ENNReal.toReal_mono (by
      rw [lintegral_smul_measure]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin_on)
      hmono).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  exact hle_c.trans (mul_le_mul_of_nonneg_left hε C.coe_nonneg)

/-- **Compatible FA gradient-norm domination (`[agarwal2021]`).**
When the comparator-weighted linear feature expectation `∫ (-⟪w*, φ⟫) dν^{κ*}` is bounded via a
relative condition number / distribution-shift inequality by `κ_rel * ‖G‖` (where `G` is the
policy gradient in `H`, e.g., when `w* = F⁻¹ G` is the NPG direction or `G` vanishes at a
stationary point), global suboptimality is bounded by transfer error plus gradient norm.
This differs from [agarwal2021] by stating the abstract Hilbert-space inequality directly in terms
of the exact advantage residual and comparator occupancy. -/
@[main_result, cite agarwal2021 "Theorem 4.4, log-linear gradient domination" (relation := adapted)]
theorem compatible_fa_stationary_subopt_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ κstar : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel κstar]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (φ : S × A → H) (wstar G : H) {κ_rel : ℝ}
    (hφ_int : Integrable (fun p : S × A ↦ ⟪wstar, φ p⟫)
      (M.occupationMeasure (stationaryPolicy κstar) μ))
    (herr_mem : MemLp (fun p : S × A ↦ M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫) 2
      (M.occupationMeasure (stationaryPolicy κstar) μ))
    (hrel : ∫ p, (-⟪wstar, φ p⟫) ∂M.occupationMeasure (stationaryPolicy κstar) μ ≤
      κ_rel * ‖G‖) :
    M.discountedReturn (stationaryPolicy κ) μ - M.discountedReturn (stationaryPolicy κstar) μ ≤
      (1 - (M.discount : ℝ))⁻¹ *
        (Real.sqrt (∫ p, (M.policyAdvantageBM κ p.1 p.2 - ⟪wstar, φ p⟫) ^ 2
            ∂M.occupationMeasure (stationaryPolicy κstar) μ) + κ_rel * ‖G‖) :=
  (M.compatible_fa_transfer_error_domination κ κstar μ φ wstar hφ_int herr_mem).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hrel _) (inv_nonneg.mpr M.one_sub_discount_pos.le))

/-! ### Part 3: Softmax policy-gradient domination on measurable `S` & finite `A` (`15.18`) -/

/-- Exact softmax policy probability `exp(θ s a) / ∑ b, exp(θ s b)` on finite action space `A`. -/
noncomputable def softmaxProb [Fintype A] (θ : S → A → ℝ) (s : S) (a : A) : ℝ :=
  Real.exp (θ s a) / ∑ b : A, Real.exp (θ s b)

omit [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A] in
theorem softmaxProb_pos [Fintype A] [Nonempty A] (θ : S → A → ℝ) (s : S) (a : A) :
    0 < softmaxProb θ s a :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun b _ ↦ Real.exp_pos (θ s b)) Finset.univ_nonempty)

omit [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A] in
theorem sum_softmaxProb_eq_one [Fintype A] [Nonempty A] (θ : S → A → ℝ) (s : S) :
    ∑ a : A, softmaxProb θ s a = 1 := by
  dsimp only [softmaxProb]
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun b _ ↦ Real.exp_pos (θ s b)) Finset.univ_nonempty).ne'

/-- Stationary Markov kernel associated with finite-action probability weights `p : S → A → ℝ`. -/
noncomputable def finiteActionKernel [Fintype A]
    (p : S → A → ℝ) : Kernel S A :=
  (Kernel.const S (Measure.count : Measure A)).withDensity
    (fun s a ↦ ENNReal.ofReal (p s a))

omit [TopologicalSpace A] in
theorem finiteActionKernel_apply_singleton [Fintype A] [MeasurableSingletonClass A]
    (p : S → A → ℝ) (hp_m : ∀ a, Measurable (fun s ↦ p s a)) (s : S) (a : A) :
    finiteActionKernel p s {a} = ENNReal.ofReal (p s a) := by
  have hm : Measurable (Function.uncurry fun s a ↦ ENNReal.ofReal (p s a)) := by
    refine Measurable.ennreal_ofReal ?_
    have : (fun q : S × A ↦ p q.1 q.2) = fun q ↦ ∑ a : A, ({a} : Set A).indicator
        (fun _ ↦ p q.1 a) q.2 := by
      ext q
      rw [Finset.sum_eq_single q.2 (fun b _ hb ↦ by simp [Set.indicator, hb.symm])
        (by simp)]
      simp [Set.indicator]
    rw [this]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    exact ((hp_m a).comp measurable_fst).indicator (measurable_snd (measurableSet_singleton a))
  rw [finiteActionKernel, Kernel.withDensity_apply _ hm, Kernel.const_apply,
    withDensity_apply _ (measurableSet_singleton a),
    show (Measure.count : Measure A).restrict {a} = Measure.dirac a by
      ext B hB; by_cases ha : a ∈ B <;> simp [ha, Measure.dirac_apply' _ hB],
    lintegral_dirac]

omit [TopologicalSpace A] in
theorem isMarkovKernel_finiteActionKernel [Fintype A] [MeasurableSingletonClass A]
    (p : S → A → ℝ) (hp_m : ∀ a, Measurable (fun s ↦ p s a))
    (hp_nn : ∀ s a, 0 ≤ p s a) (hp_sum : ∀ s, ∑ a : A, p s a = 1) :
    IsMarkovKernel (finiteActionKernel p) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  have huniv : (Set.univ : Set A) = ⋃ a ∈ (Finset.univ : Finset A), ({a} : Set A) := by
    ext a; simp
  rw [huniv, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a)]
  simp_rw [finiteActionKernel_apply_singleton p hp_m s]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp_nn s a), hp_sum s, ENNReal.ofReal_one]

omit [TopologicalSpace A] in
theorem integral_finiteActionKernel [Fintype A] [MeasurableSingletonClass A]
    (p : S → A → ℝ) (hp_m : ∀ a, Measurable (fun s ↦ p s a))
    (hp_nn : ∀ s a, 0 ≤ p s a) (hp_sum : ∀ s, ∑ a : A, p s a = 1)
    (s : S) (f : A → ℝ) :
    ∫ a, f a ∂finiteActionKernel p s = ∑ a : A, p s a * f a := by
  have : IsMarkovKernel (finiteActionKernel p) :=
    isMarkovKernel_finiteActionKernel p hp_m hp_nn hp_sum
  have hm : Measurable (Function.uncurry fun s a ↦ ENNReal.ofReal (p s a)) := by
    refine Measurable.ennreal_ofReal ?_
    have : (fun q : S × A ↦ p q.1 q.2) = fun q ↦ ∑ a : A, ({a} : Set A).indicator
        (fun _ ↦ p q.1 a) q.2 := by
      ext q
      rw [Finset.sum_eq_single q.2 (fun b _ hb ↦ by simp [Set.indicator, hb.symm])
        (by simp)]
      simp [Set.indicator]
    rw [this]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    exact ((hp_m a).comp measurable_fst).indicator (measurable_snd (measurableSet_singleton a))
  have hms : Measurable (fun a : A ↦ ENNReal.ofReal (p s a)) :=
    ENNReal.measurable_ofReal.comp (measurable_of_countable _)
  rw [finiteActionKernel, Kernel.withDensity_apply _ hm, Kernel.const_apply,
    integral_withDensity_eq_integral_toReal_smul hms
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_fintype]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hp_nn s a), smul_eq_mul,
      show (Measure.count : Measure A).real {a} = 1 by simp]
    ring
  · exact Integrable.of_finite

/-- **Softmax policy-gradient domination on arbitrary measurable `S` and finite `A`
(`[agarwal2021]`).** For any measurable softmax policy `π_θ` with action probability floor
`∀ s a, c ≤ π_θ(a | s)` (`0 < c`) and state-occupancy concentrability `ν_S^{κ*} ≤ C • ν_S^{π_θ}`,
the global suboptimality gap is bounded by `C / ((1 - γ) * c)` times the `ν_S^{π_θ}`-expected
`ℓ¹` softmax gradient density `∑ a, |π_θ(a | s) * A^{π_θ}(s, a)|`. This differs from [agarwal2021]
by handling arbitrary measurable state spaces `S` under cost minimization. -/
@[main_result, cite agarwal2021 "Theorem 4.1, softmax gradient domination" (relation := adapted)]
theorem softmax_gradient_domination_general [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (θ : S → A → ℝ) (hθ_m : ∀ a, Measurable (fun s ↦ θ s a))
    (κstar : Kernel S A) [IsMarkovKernel κstar]
    (μ : Measure S) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) {C : ℝ≥0}
    (hfloor : ∀ s a, c ≤ softmaxProb θ s a)
    (hconc :
      haveI : IsMarkovKernel (finiteActionKernel (softmaxProb θ)) :=
        isMarkovKernel_finiteActionKernel _
          (fun a ↦ (Real.measurable_exp.comp (hθ_m a)).div
            (Finset.measurable_sum Finset.univ fun b _ ↦ Real.measurable_exp.comp (hθ_m b)))
          (fun s a ↦ (softmaxProb_pos θ s a).le) (sum_softmaxProb_eq_one θ)
      M.stateOccupationMeasure (stationaryPolicy κstar) μ ≤
        (C : ℝ≥0∞) • M.stateOccupationMeasure
          (stationaryPolicy (finiteActionKernel (softmaxProb θ))) μ) :
    haveI : IsMarkovKernel (finiteActionKernel (softmaxProb θ)) :=
      isMarkovKernel_finiteActionKernel _
        (fun a ↦ (Real.measurable_exp.comp (hθ_m a)).div
          (Finset.measurable_sum Finset.univ fun b _ ↦ Real.measurable_exp.comp (hθ_m b)))
        (fun s a ↦ (softmaxProb_pos θ s a).le) (sum_softmaxProb_eq_one θ)
    let κ := finiteActionKernel (softmaxProb θ)
    M.discountedReturn (stationaryPolicy κ) μ - M.discountedReturn (stationaryPolicy κstar) μ ≤
      ((C : ℝ) / ((1 - (M.discount : ℝ)) * c)) *
        ∫ s, (∑ a : A, |softmaxProb θ s a * M.policyAdvantageBM κ s a|)
          ∂M.stateOccupationMeasure (stationaryPolicy κ) μ := by
  let hp_m : ∀ a, Measurable (fun s ↦ softmaxProb θ s a) := fun a ↦
    (Real.measurable_exp.comp (hθ_m a)).div
      (Finset.measurable_sum Finset.univ fun b _ ↦ Real.measurable_exp.comp (hθ_m b))
  let hp_nn : ∀ s a, 0 ≤ softmaxProb θ s a := fun s a ↦ (softmaxProb_pos θ s a).le
  have : IsMarkovKernel (finiteActionKernel (softmaxProb θ)) :=
    isMarkovKernel_finiteActionKernel _ hp_m hp_nn (sum_softmaxProb_eq_one θ)
  let κ := finiteActionKernel (softmaxProb θ)
  have h1 := M.policyValue_sub_le_advantage_concentrability κ κstar μ hconc
  dsimp only
  rw [show (C : ℝ) / ((1 - (M.discount : ℝ)) * c) =
      ((C : ℝ) / (1 - (M.discount : ℝ))) * c⁻¹ by field_simp [M.one_sub_discount_pos.ne', hc.ne'],
    mul_assoc, ← integral_const_mul]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg C.coe_nonneg M.one_sub_discount_pos.le))
  let ν := M.stateOccupationMeasure (stationaryPolicy κ) μ
  have hpt (s : S) :
      max 0 (-∫ a, M.policyAdvantageBM κ s a ∂κstar s) ≤
        c⁻¹ * ∑ a : A, |softmaxProb θ s a * M.policyAdvantageBM κ s a| := by
    refine max_le (mul_nonneg (inv_nonneg.mpr hc.le)
      (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)) ?_
    have hmax (a : A) :
        -M.policyAdvantageBM κ s a ≤
          c⁻¹ * ∑ b : A, |softmaxProb θ s b * M.policyAdvantageBM κ s b| := by
      have hpa : c * |M.policyAdvantageBM κ s a| ≤
          |softmaxProb θ s a * M.policyAdvantageBM κ s a| := by
        rw [abs_mul, abs_of_nonneg (hp_nn s a)]
        exact mul_le_mul_of_nonneg_right (hfloor s a) (abs_nonneg _)
      have hsingle : |softmaxProb θ s a * M.policyAdvantageBM κ s a| ≤
          ∑ b : A, |softmaxProb θ s b * M.policyAdvantageBM κ s b| :=
        Finset.single_le_sum (f := fun b : A ↦ |softmaxProb θ s b * M.policyAdvantageBM κ s b|)
          (fun b _ ↦ abs_nonneg _) (Finset.mem_univ a)
      calc -M.policyAdvantageBM κ s a
          ≤ |M.policyAdvantageBM κ s a| := neg_le_abs _
        _ = c⁻¹ * (c * |M.policyAdvantageBM κ s a|) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ∑ b : A, |softmaxProb θ s b * M.policyAdvantageBM κ s b| :=
            mul_le_mul_of_nonneg_left (hpa.trans hsingle) (inv_nonneg.mpr hc.le)
    have hi : Integrable (fun a ↦ M.policyAdvantageBM κ s a) (κstar s) :=
      Integrable.of_finite
    calc -∫ a, M.policyAdvantageBM κ s a ∂κstar s
        = ∫ a, (-M.policyAdvantageBM κ s a) ∂κstar s := (integral_neg _).symm
      _ ≤ ∫ _a, (c⁻¹ * ∑ b : A, |softmaxProb θ s b * M.policyAdvantageBM κ s b|) ∂κstar s :=
          integral_mono hi.neg (integrable_const _) hmax
      _ = c⁻¹ * ∑ b : A, |softmaxProb θ s b * M.policyAdvantageBM κ s b| := by simp
  have hB : 0 ≤ M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖ :=
    add_nonneg M.costBound_nonneg
      (mul_nonneg (by linarith [M.discount_nonneg]) (norm_nonneg _))
  have hlhs_int : Integrable (fun s ↦ max 0 (-∫ a, M.policyAdvantageBM κ s a ∂κstar s)) ν :=
    Integrable.of_bound
      (measurable_const.max
        (((M.measurable_policyAdvantageBM κ).stronglyMeasurable.integral_kernel_prod_right'
          (κ := κstar)).measurable.neg)).aestronglyMeasurable
      (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        refine max_le hB ?_
        have hi : Integrable (fun a ↦ M.policyAdvantageBM κ s a) (κstar s) :=
          Integrable.of_finite
        calc -∫ a, M.policyAdvantageBM κ s a ∂κstar s
            ≤ |∫ a, M.policyAdvantageBM κ s a ∂κstar s| := neg_le_abs _
          _ = ‖∫ a, M.policyAdvantageBM κ s a ∂κstar s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.policyAdvantageBM κ s a‖ ∂κstar s := norm_integral_le_integral_norm _
          _ ≤ ∫ _a, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖) ∂κstar s :=
              integral_mono hi.norm (integrable_const _)
                (fun a ↦ by simpa only [Real.norm_eq_abs] using M.abs_policyAdvantageBM_le κ s a)
          _ = _ := by simp)
  have hrhs_m : Measurable (fun s : S ↦
      c⁻¹ * ∑ a : A, |softmaxProb θ s a * M.policyAdvantageBM κ s a|) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ ↦
      continuous_abs.measurable.comp ((hp_m a).mul ((M.measurable_policyAdvantageBM κ).comp
        (measurable_id.prodMk measurable_const))))
  have hrhs_int : Integrable (fun s ↦
      c⁻¹ * ∑ a : A, |softmaxProb θ s a * M.policyAdvantageBM κ s a|) ν :=
    Integrable.of_bound hrhs_m.aestronglyMeasurable
      (c⁻¹ * ((Fintype.card A : ℝ) *
        (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖)))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le)
          (Finset.sum_nonneg fun a _ ↦ abs_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
        calc ∑ a : A, |softmaxProb θ s a * M.policyAdvantageBM κ s a|
            ≤ ∑ _a : A, (M.costBound + (1 + (M.discount : ℝ)) * ‖M.policyValueBM κ‖) :=
              Finset.sum_le_sum fun a _ ↦ by
                rw [abs_mul, abs_of_nonneg (hp_nn s a)]
                have hp1 : softmaxProb θ s a ≤ 1 := by
                  rw [← sum_softmaxProb_eq_one θ s]
                  exact Finset.single_le_sum (fun b _ ↦ hp_nn s b) (Finset.mem_univ a)
                exact (mul_le_mul hp1 (M.abs_policyAdvantageBM_le κ s a)
                  (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          _ = _ := by simp; ring)
  exact integral_mono hlhs_int hrhs_int hpt

end OptimizationDynamics.GeneralMDP
