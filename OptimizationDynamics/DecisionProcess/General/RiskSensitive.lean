/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.Bellman
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-!
# Entropic risk-sensitive discounted MDPs (`14.34`)

This module formalizes entropic (exponential-utility) risk-sensitive discounted Markov decision
processes on arbitrary measurable state spaces `S` and Polish Borel action spaces `A`, building
directly on `GeneralMDP S A` and `BoundedMeasurable S`:

* `entropicRisk β ν f = (1 / β) * log (∫ s', exp (β * f s') ∂ν)` for `β > 0` and any
  probability measure `ν`:
  - translation equivariance (`entropicRisk_add_const`), monotonicity (`entropicRisk_mono`),
  - exact 1-Lipschitz continuity in the supremum norm and Jensen risk-aversion inequality
    (`entropic_risk_sup_lipschitz_and_jensen`),
  - monotonicity in the risk-aversion parameter `0 < β₁ ≤ β₂` (`entropicRisk_mono_beta`).
* `riskSensitiveBellmanBM`: entropic risk-sensitive Bellman optimality operator on
  `BoundedMeasurable S`:
  - `risk_sensitive_bellman_contracting`: exact `γ`-contraction on `BoundedMeasurable S`.
  - `risk_sensitive_optimal_policy_exists`: measurable deterministic optimal stationary policy
    attaining the unique fixed point `v*_β` and dominating every admissible stationary Markov
    policy.
  - `risk_sensitive_optimal_value_mono_beta`: `v*_{neutral} ≤ v*_{β₁} ≤ v*_{β₂}` for
    `0 < β₁ ≤ β₂`.
  - `risk_sensitive_certainty_equiv_recursion`: exact exponential certainty-equivalent
    multiplicative dynamic programming recursion for finite horizons.

## References

* [howard1972] for exponential-utility risk-sensitive Markov decision processes.
* [bauerle2014] for risk-sensitive dynamic programming on general Borel spaces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

/-! ### Entropic risk functional on `BoundedMeasurable S` -/

section EntropicRisk

variable {S : Type*} [MeasurableSpace S]

/-- Embed `fun s ↦ exp (β * f s)` as a `BoundedMeasurable S`. -/
noncomputable def expScaleBM (β : ℝ) (f : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := Real.exp (β * f s)
  measurable_toFun := Real.continuous_exp.measurable.comp (f.measurable.const_mul β)
  exists_bound := ⟨Real.exp (|β| * ‖f‖), fun s ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc β * f s ≤ |β * f s| := le_abs_self _
      _ = |β| * |f s| := abs_mul β (f s)
      _ ≤ |β| * ‖f‖ := mul_le_mul_of_nonneg_left (f.abs_apply_le_norm s) (abs_nonneg β)⟩

@[simp] theorem expScaleBM_apply (β : ℝ) (f : BoundedMeasurable S) (s : S) :
    expScaleBM β f s = Real.exp (β * f s) := rfl

/-- Entropic risk functional `ρ_β(ν, f) = β⁻¹ * log (∫ exp(β f) dν)` for a probability measure
`ν` and bounded measurable cost function `f`. -/
noncomputable def entropicRisk (β : ℝ) (ν : Measure S) (f : BoundedMeasurable S) : ℝ :=
  β⁻¹ * Real.log (∫ s', Real.exp (β * f s') ∂ν)

theorem integral_exp_mul_pos (β : ℝ) (ν : Measure S) [IsProbabilityMeasure ν]
    (f : BoundedMeasurable S) :
    0 < ∫ s', Real.exp (β * f s') ∂ν := by
  have hlo : ∀ s', Real.exp (-(|β| * ‖f‖)) ≤ Real.exp (β * f s') := fun s' ↦ by
    refine Real.exp_le_exp.mpr ?_
    have h1 : |β * f s'| ≤ |β| * ‖f‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (f.abs_apply_le_norm s') (abs_nonneg β)
    linarith [(abs_le.mp h1).1]
  have hle : Real.exp (-(|β| * ‖f‖)) ≤ ∫ s', Real.exp (β * f s') ∂ν := by
    calc Real.exp (-(|β| * ‖f‖))
        = ∫ _s', Real.exp (-(|β| * ‖f‖)) ∂ν := by simp
      _ ≤ ∫ s', Real.exp (β * f s') ∂ν :=
          integral_mono (integrable_const _) ((expScaleBM β f).integrable ν) hlo
  exact lt_of_lt_of_le (Real.exp_pos _) hle

theorem entropicRisk_const {β : ℝ} (hβ : 0 < β) (ν : Measure S) [IsProbabilityMeasure ν]
    (c : ℝ) :
    entropicRisk β ν (BoundedMeasurable.const S c) = c := by
  simp only [entropicRisk, BoundedMeasurable.const_apply, integral_const, probReal_univ,
    one_smul, Real.log_exp]
  field_simp [hβ.ne']

theorem entropicRisk_add_const {β : ℝ} (hβ : 0 < β) (ν : Measure S) [IsProbabilityMeasure ν]
    (f : BoundedMeasurable S) (c : ℝ) :
    entropicRisk β ν (f + BoundedMeasurable.const S c) = entropicRisk β ν f + c := by
  have hpos := integral_exp_mul_pos β ν f
  have hEq : (fun s' ↦ Real.exp (β * (f + BoundedMeasurable.const S c) s')) =
      fun s' ↦ Real.exp (β * c) * Real.exp (β * f s') := by
    funext s'
    simp only [BoundedMeasurable.add_apply, BoundedMeasurable.const_apply, mul_add, Real.exp_add]
    ring
  rw [entropicRisk, hEq, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne',
    Real.log_exp, mul_add, inv_mul_cancel_left₀ hβ.ne', add_comm]
  rfl

theorem entropicRisk_mono {β : ℝ} (hβ : 0 < β) (ν : Measure S) [IsProbabilityMeasure ν]
    {f g : BoundedMeasurable S} (hfg : f ≤ g) :
    entropicRisk β ν f ≤ entropicRisk β ν g := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hβ.le)
  refine Real.log_le_log (integral_exp_mul_pos β ν f) ?_
  exact integral_mono ((expScaleBM β f).integrable ν) ((expScaleBM β g).integrable ν)
    fun s' ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hfg s') hβ.le)

theorem abs_entropicRisk_le_norm {β : ℝ} (hβ : 0 < β) (ν : Measure S) [IsProbabilityMeasure ν]
    (f : BoundedMeasurable S) :
    |entropicRisk β ν f| ≤ ‖f‖ := by
  have hlo : BoundedMeasurable.const S (-‖f‖) ≤ f := fun s ↦ by
    simpa only [BoundedMeasurable.const_apply] using (abs_le.mp (f.abs_apply_le_norm s)).1
  have hhi : f ≤ BoundedMeasurable.const S ‖f‖ := fun s ↦ by
    simpa only [BoundedMeasurable.const_apply] using (abs_le.mp (f.abs_apply_le_norm s)).2
  rw [abs_le]
  exact ⟨by simpa only [entropicRisk_const hβ ν] using entropicRisk_mono hβ ν hlo,
    by simpa only [entropicRisk_const hβ ν] using entropicRisk_mono hβ ν hhi⟩

/-- **1-Lipschitz supremum sensitivity and Jensen risk-aversion inequality (`14.34`).** For any
`β > 0`, arbitrary measurable space `S`, probability measure `ν`, and `f, g : BoundedMeasurable S`:
1. `|ρ_β(ν, f) - ρ_β(ν, g)| ≤ ‖f - g‖` (exact nonexpansiveness in supremum norm);
2. `∫ f dν ≤ ρ_β(ν, f)` (risk aversion via Jensen's inequality).

Adapted from [howard1972] and [bauerle2014]: differs from the sources by stating the bounds on
`BoundedMeasurable S` over arbitrary measurable spaces `S` without topology assumptions. -/
@[main_result, cite bauerle2014 "Section 2, entropic risk measure" (relation := adapted)]
theorem entropic_risk_sup_lipschitz_and_jensen {β : ℝ} (hβ : 0 < β)
    (ν : Measure S) [IsProbabilityMeasure ν] (f g : BoundedMeasurable S) :
    |entropicRisk β ν f - entropicRisk β ν g| ≤ ‖f - g‖ ∧
      ∫ s', f s' ∂ν ≤ entropicRisk β ν f := by
  constructor
  · have hfg : f ≤ g + BoundedMeasurable.const S ‖f - g‖ := fun s ↦ by
      simp only [BoundedMeasurable.add_apply, BoundedMeasurable.const_apply]
      linarith [(abs_le.mp ((f - g).abs_apply_le_norm s)).2,
        show (f - g) s = f s - g s from rfl]
    have hgf : g ≤ f + BoundedMeasurable.const S ‖f - g‖ := fun s ↦ by
      simp only [BoundedMeasurable.add_apply, BoundedMeasurable.const_apply]
      linarith [(abs_le.mp ((f - g).abs_apply_le_norm s)).1,
        show (f - g) s = f s - g s from rfl]
    rw [abs_sub_le_iff]
    constructor
    · linarith [entropicRisk_mono hβ ν hfg, entropicRisk_add_const hβ ν g ‖f - g‖]
    · linarith [entropicRisk_mono hβ ν hgf, entropicRisk_add_const hβ ν f ‖f - g‖]
  · set m := ∫ s', f s' ∂ν
    have hexp_ge : ∀ s', 1 + β * (f s' - m) ≤ Real.exp (β * (f s' - m)) := fun s' ↦ by
      linarith [Real.add_one_le_exp (β * (f s' - m))]
    have hint_ge : 1 ≤ ∫ s', Real.exp (β * (f s' - m)) ∂ν := by
      have h1 : ∫ s', (1 + β * (f s' - m)) ∂ν = 1 := by
        have hi_sub : Integrable (fun s' ↦ f s' - m) ν := (f.integrable ν).sub (integrable_const m)
        rw [integral_add (integrable_const (1 : ℝ)) (hi_sub.const_mul β),
          integral_const_mul, integral_sub (f.integrable ν) (integrable_const m)]
        simp [m]
      calc (1 : ℝ) = ∫ s', (1 + β * (f s' - m)) ∂ν := h1.symm
        _ ≤ ∫ s', Real.exp (β * (f s' - m)) ∂ν :=
            integral_mono ((integrable_const _).add
              (((f.integrable ν).sub (integrable_const m)).const_mul β))
              ((expScaleBM β (f - BoundedMeasurable.const S m)).integrable ν) hexp_ge
    have h0 : 0 ≤ entropicRisk β ν (f - BoundedMeasurable.const S m) := by
      rw [entropicRisk]
      exact mul_nonneg (inv_nonneg.mpr hβ.le) (Real.log_nonneg hint_ge)
    have hadd := entropicRisk_add_const hβ ν (f - BoundedMeasurable.const S m) m
    have heq : (f - BoundedMeasurable.const S m) + BoundedMeasurable.const S m = f := by
      ext s; simp
    rw [heq] at hadd
    linarith

/-- Monotonicity of the entropic risk functional in the risk-aversion parameter `0 < β₁ ≤ β₂`. -/
theorem entropicRisk_mono_beta {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (ν : Measure S) [IsProbabilityMeasure ν] (f : BoundedMeasurable S) :
    entropicRisk β₁ ν f ≤ entropicRisk β₂ ν f := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  set p : ℝ := β₂ / β₁
  have hp : 1 ≤ p := (one_le_div hβ₁).mpr hβ
  set u₀ : ℝ := ∫ s', Real.exp (β₁ * f s') ∂ν
  have hu₀ : 0 < u₀ := integral_exp_mul_pos β₁ ν f
  -- Tangent-line inequality for convex `t ↦ t^p` on `(0, ∞)` at `u₀`:
  -- `u₀^p + p * u₀^(p - 1) * (u - u₀) ≤ u^p` for all `u > 0`.
  have htan : ∀ u : ℝ, 0 < u → u₀ ^ p + p * u₀ ^ (p - 1) * (u - u₀) ≤ u ^ p := fun u hu ↦ by
    set r := u / u₀
    have hr : 0 < r := div_pos hu hu₀
    have hbern : 1 + p * (r - 1) ≤ r ^ p := by
      have hinv_p : 0 < p⁻¹ := inv_pos.mpr (by linarith)
      have hq : 0 ≤ 1 - p⁻¹ := by
        have : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
        linarith
      have hyoung : r ≤ p⁻¹ * r ^ p + (1 - p⁻¹) * 1 := by
        have h := Real.geom_mean_le_arith_mean2_weighted hinv_p.le hq
          (Real.rpow_nonneg hr.le p) zero_le_one (by linarith)
        rw [← Real.rpow_mul hr.le, mul_inv_cancel₀ (by linarith), Real.rpow_one,
          Real.one_rpow, mul_one] at h
        exact h
      have := mul_le_mul_of_nonneg_left hyoung (show 0 ≤ p by linarith)
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
      have hcancel : p * (1 - p⁻¹) = p - 1 := by field_simp [(by linarith : p ≠ 0)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hu₀.le p)
    have hpow_r : u₀ ^ p * r ^ p = u ^ p := by
      rw [← Real.mul_rpow hu₀.le hr.le, mul_div_cancel₀ _ hu₀.ne']
    have hpow_u : u₀ ^ p * (p * (r - 1)) = p * u₀ ^ (p - 1) * (u - u₀) := by
      have h1 : u₀ ^ p = u₀ ^ (p - 1) * u₀ := by
        rw [← Real.rpow_add_one hu₀.ne', sub_add_cancel]
      rw [h1]
      dsimp only [r]
      field_simp [hu₀.ne']
    linarith
  have hpoint : ∀ s', u₀ ^ p + p * u₀ ^ (p - 1) * (Real.exp (β₁ * f s') - u₀) ≤
      Real.exp (β₂ * f s') := fun s' ↦ by
    have h := htan (Real.exp (β₁ * f s')) (Real.exp_pos _)
    have heq : (Real.exp (β₁ * f s')) ^ p = Real.exp (β₂ * f s') := by
      rw [← Real.exp_mul]
      congr 1
      dsimp only [p]
      field_simp [hβ₁.ne']
    linarith
  have hint : u₀ ^ p ≤ ∫ s', Real.exp (β₂ * f s') ∂ν := by
    have hL : ∫ s', (u₀ ^ p + p * u₀ ^ (p - 1) * (Real.exp (β₁ * f s') - u₀)) ∂ν = u₀ ^ p := by
      have hi_e : Integrable (fun s' ↦ Real.exp (β₁ * f s')) ν := (expScaleBM β₁ f).integrable ν
      have hi_sub : Integrable (fun s' ↦ Real.exp (β₁ * f s') - u₀) ν :=
        hi_e.sub (integrable_const u₀)
      rw [integral_add (integrable_const _) (hi_sub.const_mul _),
        integral_const_mul, integral_sub hi_e (integrable_const u₀)]
      simp [u₀]
    calc u₀ ^ p
        = ∫ s', (u₀ ^ p + p * u₀ ^ (p - 1) * (Real.exp (β₁ * f s') - u₀)) ∂ν := hL.symm
      _ ≤ ∫ s', Real.exp (β₂ * f s') ∂ν :=
          integral_mono ((integrable_const _).add
            ((((expScaleBM β₁ f).integrable ν).sub (integrable_const u₀)).const_mul _))
            ((expScaleBM β₂ f).integrable ν) hpoint
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hu₀ p) hint
  rw [Real.log_rpow hu₀] at hlog
  have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ₂.le)
  rw [entropicRisk, entropicRisk]
  have hcoef : β₂⁻¹ * p = β₁⁻¹ := by
    dsimp only [p]; field_simp [hβ₁.ne', hβ₂.ne']
  linarith [show β₂⁻¹ * (p * Real.log u₀) = β₁⁻¹ * Real.log u₀ by rw [← mul_assoc, hcoef]]

end EntropicRisk

/-! ### Entropic risk-sensitive Bellman operators on `GeneralMDP S A` -/

section RiskSensitiveMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Pointwise entropic risk-sensitive action value
`Q_β(v)(s, a) = c(s, a) + γ * ρ_β(P(· | s, a), v)`. -/
noncomputable def riskSensitiveActionValue (β : ℝ) (v : BoundedMeasurable S)
    (s : S) (a : A) : ℝ :=
  M.cost s a + M.discount * entropicRisk β (M.transition (s, a)) v

/-- Pointwise entropic risk-sensitive Bellman optimality operator. -/
noncomputable def riskSensitiveBellmanFun (β : ℝ) (v : BoundedMeasurable S) (s : S) : ℝ :=
  ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.riskSensitiveActionValue β
    v)) s

theorem riskSensitiveActionValue_measurable_left (β : ℝ) (v : BoundedMeasurable S) (a : A) :
    Measurable (fun s ↦ M.riskSensitiveActionValue β v s a) := by
  have hcost : Measurable (fun s ↦ M.cost s a) :=
    M.measurable_cost.comp (measurable_id.prodMk measurable_const)
  have hint : Measurable (fun s ↦ ∫ s', (expScaleBM β v) s' ∂M.transition (s, a)) :=
    (((expScaleBM β v).stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp (measurable_id.prodMk measurable_const)
  have hrisk : Measurable (fun s ↦ entropicRisk β (M.transition (s, a)) v) :=
    (Real.measurable_log.comp hint).const_mul β⁻¹
  exact hcost.add (hrisk.const_mul _)

theorem abs_riskSensitiveActionValue_le {β : ℝ} (hβ : 0 < β) (v : BoundedMeasurable S)
    (s : S) (a : A) :
    |M.riskSensitiveActionValue β v s a| ≤ M.costBound + M.discount * ‖v‖ := by
  calc |M.riskSensitiveActionValue β v s a|
      ≤ |M.cost s a| + |M.discount * entropicRisk β (M.transition (s, a)) v| := abs_add_le _ _
    _ = |M.cost s a| + M.discount * |entropicRisk β (M.transition (s, a)) v| := by
        rw [abs_mul, abs_of_nonneg M.discount_nonneg]
    _ ≤ M.costBound + M.discount * ‖v‖ :=
        add_le_add (M.abs_cost_le_costBound s a)
          (mul_le_mul_of_nonneg_left (abs_entropicRisk_le_norm hβ _ v) M.discount_nonneg)

theorem abs_riskSensitiveActionValue_sub_le {β : ℝ} (hβ : 0 < β)
    (v w : BoundedMeasurable S) (s : S) (a : A) :
    |M.riskSensitiveActionValue β v s a - M.riskSensitiveActionValue β w s a| ≤
      M.discount * ‖v - w‖ := by
  have hdiff : M.riskSensitiveActionValue β v s a - M.riskSensitiveActionValue β w s a =
      M.discount * (entropicRisk β (M.transition (s, a)) v -
        entropicRisk β (M.transition (s, a)) w) := by
    simp only [riskSensitiveActionValue]; ring
  rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
  exact mul_le_mul_of_nonneg_left (entropic_risk_sup_lipschitz_and_jensen hβ _ v w).1
    M.discount_nonneg

theorem continuous_riskSensitiveActionValue_right (β : ℝ) (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) (s : S) :
    Continuous (M.riskSensitiveActionValue β v s) := by
  have hlog : Continuous (fun a ↦ Real.log (∫ s', Real.exp (β * v s') ∂M.transition (s, a))) :=
    Continuous.log (hker (expScaleBM β v) s) fun a ↦ (integral_exp_mul_pos β _ v).ne'
  exact (hcost_cont s).add ((hlog.const_mul β⁻¹).const_mul _)

variable [BorelSpace A] [PolishSpace A]

/-- Entropic risk-sensitive Bellman optimality operator on `BoundedMeasurable S`. -/
noncomputable def riskSensitiveBellmanBM {β : ℝ} (hβ : 0 < β)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun := M.riskSensitiveBellmanFun β v
  measurable_toFun := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable A
    exact ParametricOptimization.measurable_minimumValue M.isCompact_admissible
      M.nonempty_admissible M.isEffrosMeasurable_admissible
      (M.riskSensitiveActionValue_measurable_left β v)
      (M.continuous_riskSensitiveActionValue_right β hcost_cont hker v)
  exists_bound := by
    refine ⟨M.costBound + M.discount * ‖v‖, fun s ↦ ?_⟩
    have hc : ContinuousOn (M.riskSensitiveActionValue β v s) (M.admissible s) :=
      (M.continuous_riskSensitiveActionValue_right β hcost_cont hker v s).continuousOn
    rw [abs_le]
    refine ⟨le_csInf ((M.nonempty_admissible s).image _) ?_, ?_⟩
    · rintro _ ⟨b, _, rfl⟩
      exact (abs_le.mp (M.abs_riskSensitiveActionValue_le hβ v s b)).1
    · obtain ⟨b, hb⟩ := M.nonempty_admissible s
      exact (csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc).bddBelow
        ⟨b, hb, rfl⟩).trans (abs_le.mp (M.abs_riskSensitiveActionValue_le hβ v s b)).2

@[simp] theorem riskSensitiveBellmanBM_apply {β : ℝ} (hβ : 0 < β)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (v : BoundedMeasurable S) (s : S) :
    M.riskSensitiveBellmanBM hβ hcost_cont hker v s = M.riskSensitiveBellmanFun β v s := rfl

/-- **Entropic risk-sensitive Bellman contraction (`14.34`).** On any measurable state space `S`
and Polish Borel action space `A` with Carathéodory cost and setwise-continuous kernel,
`M.riskSensitiveBellmanBM` is a `discount`-contraction on `BoundedMeasurable S`.

Adapted from [bauerle2014] and [howard1972]: differs from the sources by using setwise continuity
in the action and `BoundedMeasurable S` over arbitrary measurable state spaces. -/
@[main_result, cite bauerle2014 "Section 3, discounted risk-sensitive optimality"
  (relation := adapted)]
theorem risk_sensitive_bellman_contracting {β : ℝ} (hβ : 0 < β)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction) :
    ContractingWith M.discount (M.riskSensitiveBellmanBM hβ hcost_cont hker) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [BoundedMeasurable.dist_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s
  have hcv : ContinuousOn (M.riskSensitiveActionValue β v s) (M.admissible s) :=
    (M.continuous_riskSensitiveActionValue_right β hcost_cont hker v s).continuousOn
  have hcw : ContinuousOn (M.riskSensitiveActionValue β w s) (M.admissible s) :=
    (M.continuous_riskSensitiveActionValue_right β hcost_cont hker w s).continuousOn
  obtain ⟨av, hav, hvalv⟩ := (M.isCompact_admissible s).exists_isMinOn
    (M.nonempty_admissible s) hcv
  obtain ⟨aw, haw, hvalw⟩ := (M.isCompact_admissible s).exists_isMinOn
    (M.nonempty_admissible s) hcw
  have hmv : M.riskSensitiveBellmanFun β v s = M.riskSensitiveActionValue β v s av :=
    (show IsLeast ((M.riskSensitiveActionValue β v s) '' M.admissible s)
        (M.riskSensitiveActionValue β v s av) from
      ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalv hb⟩).csInf_eq
  have hmw : M.riskSensitiveBellmanFun β w s = M.riskSensitiveActionValue β w s aw :=
    (show IsLeast ((M.riskSensitiveActionValue β w s) '' M.admissible s)
        (M.riskSensitiveActionValue β w s aw) from
      ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalw hb⟩).csInf_eq
  have hlev (a : A) (ha : a ∈ M.admissible s) :
      M.riskSensitiveBellmanFun β v s ≤ M.riskSensitiveActionValue β v s a :=
    csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv).bddBelow ⟨a, ha, rfl⟩
  have hlew (a : A) (ha : a ∈ M.admissible s) :
      M.riskSensitiveBellmanFun β w s ≤ M.riskSensitiveActionValue β w s a :=
    csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcw).bddBelow ⟨a, ha, rfl⟩
  have hbd (a : A) : |M.riskSensitiveActionValue β v s a - M.riskSensitiveActionValue β w s a| ≤
      M.discount * dist v w := by
    simpa only [dist_eq_norm] using M.abs_riskSensitiveActionValue_sub_le hβ v w s a
  rw [riskSensitiveBellmanBM_apply, riskSensitiveBellmanBM_apply, abs_sub_le_iff]
  exact ⟨by linarith [hlev aw haw, hmw, (abs_sub_le_iff.mp (hbd aw)).1],
    by linarith [hlew av hav, hmv, (abs_sub_le_iff.mp (hbd av)).2]⟩

/-- Unique bounded measurable optimal risk-sensitive value function `v*_β`. -/
noncomputable def riskSensitiveOptimalValueBM {β : ℝ} (hβ : 0 < β)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction) :
    BoundedMeasurable S :=
  (M.risk_sensitive_bellman_contracting hβ hcost_cont hker).fixedPoint
    (M.riskSensitiveBellmanBM hβ hcost_cont hker)

/-- Entropic risk-sensitive policy evaluation operator for a stationary Markov kernel `κ`. -/
noncomputable def riskSensitivePolicyOp (β : ℝ) (κ : Kernel S A) [IsMarkovKernel κ]
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := ∫ a, M.riskSensitiveActionValue β v s a ∂κ s
  measurable_toFun := by
    have hcost : Measurable (Function.uncurry M.cost) := M.measurable_cost
    have hint : Measurable (fun p : S × A ↦ ∫ s', (expScaleBM β v) s' ∂M.transition p) :=
      (((expScaleBM β v).stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable
    have hQ : Measurable (Function.uncurry (M.riskSensitiveActionValue β v)) :=
      hcost.add (((Real.measurable_log.comp hint).const_mul β⁻¹).const_mul _)
    exact (hQ.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  exists_bound := by
    by_cases hβ : 0 < β
    · refine ⟨M.costBound + M.discount * ‖v‖, fun s ↦ ?_⟩
      have hQint : Integrable (fun a ↦ M.riskSensitiveActionValue β v s a) (κ s) := by
        have hQ : Measurable (Function.uncurry (M.riskSensitiveActionValue β v)) := by
          have hint : Measurable (fun p : S × A ↦ ∫ s', (expScaleBM β v) s' ∂M.transition p) :=
            (((expScaleBM β v).stronglyMeasurable.comp_measurable
              (measurable_snd (α := S × A))).integral_kernel_prod_right'
                (κ := M.transition)).measurable
          exact M.measurable_cost.add (((Real.measurable_log.comp hint).const_mul β⁻¹).const_mul _)
        exact Integrable.of_bound
          (hQ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
          (M.costBound + M.discount * ‖v‖) (Eventually.of_forall fun a ↦ by
            simpa only [Real.norm_eq_abs] using M.abs_riskSensitiveActionValue_le hβ v s a)
      calc |∫ a, M.riskSensitiveActionValue β v s a ∂κ s|
          = ‖∫ a, M.riskSensitiveActionValue β v s a ∂κ s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖M.riskSensitiveActionValue β v s a‖ ∂κ s := norm_integral_le_integral_norm _
        _ ≤ ∫ _a, (M.costBound + M.discount * ‖v‖) ∂κ s :=
            integral_mono hQint.norm (integrable_const _) fun a ↦ by
              simpa only [Real.norm_eq_abs] using M.abs_riskSensitiveActionValue_le hβ v s a
        _ = M.costBound + M.discount * ‖v‖ := by simp
    · refine ⟨M.costBound + M.discount * (if β = 0 then 0 else ‖v‖), fun s ↦ ?_⟩
      by_cases hβ0 : β = 0
      · simp only [hβ0, ite_true, entropicRisk, riskSensitiveActionValue, inv_zero, zero_mul,
          mul_zero, add_zero]
        calc |∫ a, M.cost s a ∂κ s|
            = ‖∫ a, M.cost s a ∂κ s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.cost s a‖ ∂κ s := norm_integral_le_integral_norm _
          _ ≤ ∫ _a, M.costBound ∂κ s :=
              integral_mono (Integrable.of_bound
                (M.measurable_cost.comp
                  (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
                M.costBound (Eventually.of_forall fun a ↦ by
                  dsimp only [Function.comp_def, Function.uncurry, id_eq]
                  simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound s a)).norm
                (integrable_const _) fun a ↦ by
                  simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound s a
          _ = M.costBound := by simp
      · have hbn : β < 0 := lt_of_le_of_ne (not_lt.mp hβ) hβ0
        have hbd (a : A) : |entropicRisk β (M.transition (s, a)) v| ≤ ‖v‖ := by
          have h1 := abs_entropicRisk_le_norm (neg_pos.mpr hbn) (M.transition (s, a)) (-v)
          have heq : entropicRisk (-β) (M.transition (s, a)) (-v) =
              -entropicRisk β (M.transition (s, a)) v := by
            simp [entropicRisk, BoundedMeasurable.neg_apply, inv_neg]
          rw [heq, abs_neg, norm_neg] at h1
          exact h1
        have hQa (a : A) : |M.riskSensitiveActionValue β v s a| ≤ M.costBound + M.discount * ‖v‖ :=
          calc |M.riskSensitiveActionValue β v s a|
              ≤ |M.cost s a| + M.discount * |entropicRisk β (M.transition (s, a)) v| := by
                dsimp only [riskSensitiveActionValue]
                simpa only [abs_mul, abs_of_nonneg M.discount_nonneg] using
                  abs_add_le (M.cost s a) (M.discount * entropicRisk β (M.transition (s, a)) v)
            _ ≤ M.costBound + M.discount * ‖v‖ :=
                add_le_add (M.abs_cost_le_costBound s a)
                  (mul_le_mul_of_nonneg_left (hbd a) M.discount_nonneg)
        have hQint : Integrable (fun a ↦ M.riskSensitiveActionValue β v s a) (κ s) := by
          have hint : Measurable (fun p : S × A ↦ ∫ s', (expScaleBM β v) s' ∂M.transition p) :=
            (((expScaleBM β v).stronglyMeasurable.comp_measurable
              (measurable_snd (α := S × A))).integral_kernel_prod_right'
                (κ := M.transition)).measurable
          have hQ : Measurable (Function.uncurry (M.riskSensitiveActionValue β v)) :=
            M.measurable_cost.add (((Real.measurable_log.comp hint).const_mul β⁻¹).const_mul _)
          exact Integrable.of_bound
            ((hQ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
              |>.aestronglyMeasurable)
            (M.costBound + M.discount * ‖v‖) (Eventually.of_forall fun a ↦ by
              simpa only [Real.norm_eq_abs] using hQa a)
        simp only [hβ0, ite_false]
        calc |∫ a, M.riskSensitiveActionValue β v s a ∂κ s|
            = ‖∫ a, M.riskSensitiveActionValue β v s a ∂κ s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.riskSensitiveActionValue β v s a‖ ∂κ s := norm_integral_le_integral_norm _
          _ ≤ ∫ _a, (M.costBound + M.discount * ‖v‖) ∂κ s :=
              integral_mono hQint.norm (integrable_const _) fun a ↦ by
                simpa only [Real.norm_eq_abs] using hQa a
          _ = M.costBound + M.discount * ‖v‖ := by simp

omit [BorelSpace A] [PolishSpace A] in
theorem riskSensitivePolicyOp_contracting {β : ℝ} (hβ : 0 < β)
    (κ : Kernel S A) [IsMarkovKernel κ] :
    ContractingWith M.discount (M.riskSensitivePolicyOp β κ) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [BoundedMeasurable.dist_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s
  have hQint (u : BoundedMeasurable S) :
      Integrable (fun a ↦ M.riskSensitiveActionValue β u s a) (κ s) := by
    have hint : Measurable (fun p : S × A ↦ ∫ s', (expScaleBM β u) s' ∂M.transition p) :=
      (((expScaleBM β u).stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable
    have hQ : Measurable (Function.uncurry (M.riskSensitiveActionValue β u)) :=
      M.measurable_cost.add (((Real.measurable_log.comp hint).const_mul β⁻¹).const_mul _)
    exact Integrable.of_bound
      (hQ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
      (M.costBound + M.discount * ‖u‖) (Eventually.of_forall fun a ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_riskSensitiveActionValue_le hβ u s a)
  change |∫ a, M.riskSensitiveActionValue β v s a ∂κ s -
      ∫ a, M.riskSensitiveActionValue β w s a ∂κ s| ≤ M.discount * dist v w
  rw [← integral_sub (hQint v) (hQint w)]
  calc |∫ a, (M.riskSensitiveActionValue β v s a - M.riskSensitiveActionValue β w s a) ∂κ s|
      = ‖∫ a, (M.riskSensitiveActionValue β v s a - M.riskSensitiveActionValue β w s a) ∂κ s‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖M.riskSensitiveActionValue β v s a - M.riskSensitiveActionValue β w s a‖ ∂κ s :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _a, (M.discount * dist v w) ∂κ s :=
        integral_mono ((hQint v).sub (hQint w)).norm (integrable_const _) fun a ↦ by
          simpa only [Real.norm_eq_abs, dist_eq_norm] using
            M.abs_riskSensitiveActionValue_sub_le hβ v w s a
    _ = M.discount * dist v w := by simp

/-- **Optimal deterministic stationary policy for entropic risk-sensitive MDPs (`14.34`).** There
exists a measurable deterministic stationary policy `f : S → A` attaining the unique fixed point
`v*_β` of `M.riskSensitiveBellmanBM` and achieving lower-or-equal risk-sensitive value than every
admissible stationary randomized Markov kernel `κ`.

Adapted from [bauerle2014] and [howard1972]: differs from the sources by using measurable Berge
selection for compact Effros-measurable actions over arbitrary measurable state spaces. -/
@[main_result, cite bauerle2014 "Theorem 3.1, optimal stationary risk-sensitive policy"
  (relation := adapted)]
theorem risk_sensitive_optimal_policy_exists {β : ℝ} (hβ : 0 < β)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction) :
    let vstar := M.riskSensitiveOptimalValueBM hβ hcost_cont hker
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.riskSensitiveActionValue β vstar s (f s) = vstar s) ∧
      ((M.riskSensitivePolicyOp_contracting hβ (Kernel.deterministic f hf)).fixedPoint
        (M.riskSensitivePolicyOp β (Kernel.deterministic f hf)) = vstar) ∧
      (∀ (κ : Kernel S A) [IsMarkovKernel κ], M.IsAdmissibleStationary κ →
        vstar ≤ (M.riskSensitivePolicyOp_contracting hβ κ).fixedPoint
          (M.riskSensitivePolicyOp β κ)) := by
  intro vstar
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have hfix : ∀ s, M.riskSensitiveBellmanFun β vstar s = vstar s := fun s ↦
    congrArg (fun g : BoundedMeasurable S ↦ g s)
      (M.risk_sensitive_bellman_contracting hβ hcost_cont hker).fixedPoint_isFixedPt
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (M.riskSensitiveActionValue_measurable_left β vstar)
    (M.continuous_riskSensitiveActionValue_right β hcost_cont hker vstar)
  have hmem : ∀ s, f s ∈ M.admissible s := fun s ↦ (hmin s).1
  have hbell_eq : ∀ s, M.riskSensitiveActionValue β vstar s (f s) = vstar s := fun s ↦
    (hmin s).2.trans (hfix s)
  have hf_fix : M.riskSensitivePolicyOp β (Kernel.deterministic f hf) vstar = vstar := by
    ext s
    change ∫ a, M.riskSensitiveActionValue β vstar s a ∂Kernel.deterministic f hf s = vstar s
    rw [Kernel.deterministic_apply, integral_dirac]
    exact hbell_eq s
  have hvf : (M.riskSensitivePolicyOp_contracting hβ (Kernel.deterministic f hf)).fixedPoint
      (M.riskSensitivePolicyOp β (Kernel.deterministic f hf)) = vstar :=
    ((M.riskSensitivePolicyOp_contracting hβ (Kernel.deterministic f hf)).fixedPoint_unique
      hf_fix).symm
  refine ⟨f, hf, hmem, hbell_eq, hvf, ?_⟩
  intro κ _ hκ
  set vκ := (M.riskSensitivePolicyOp_contracting hβ κ).fixedPoint (M.riskSensitivePolicyOp β κ)
  have hmono_op {v w : BoundedMeasurable S} (hvw : v ≤ w) :
      M.riskSensitivePolicyOp β κ v ≤ M.riskSensitivePolicyOp β κ w := fun s ↦ by
    have hQint (u : BoundedMeasurable S) :
        Integrable (fun a ↦ M.riskSensitiveActionValue β u s a) (κ s) := by
      have hint : Measurable (fun p : S × A ↦ ∫ s', (expScaleBM β u) s' ∂M.transition p) :=
        (((expScaleBM β u).stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
            (κ := M.transition)).measurable
      have hQ : Measurable (Function.uncurry (M.riskSensitiveActionValue β u)) :=
        M.measurable_cost.add (((Real.measurable_log.comp hint).const_mul β⁻¹).const_mul _)
      exact Integrable.of_bound
        (hQ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
        (M.costBound + M.discount * ‖u‖) (Eventually.of_forall fun a ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_riskSensitiveActionValue_le hβ u s a)
    exact integral_mono (hQint v) (hQint w) fun a ↦
      add_le_add_right (mul_le_mul_of_nonneg_left (entropicRisk_mono hβ _ hvw) M.discount_nonneg) _
  have hT_le (v : BoundedMeasurable S) :
      M.riskSensitiveBellmanBM hβ hcost_cont hker v ≤ M.riskSensitivePolicyOp β κ v := fun s ↦ by
    have hQint : Integrable (fun a ↦ M.riskSensitiveActionValue β v s a) (κ s) := by
      have hint : Measurable (fun p : S × A ↦ ∫ s', (expScaleBM β v) s' ∂M.transition p) :=
        (((expScaleBM β v).stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
            (κ := M.transition)).measurable
      have hQ : Measurable (Function.uncurry (M.riskSensitiveActionValue β v)) :=
        M.measurable_cost.add (((Real.measurable_log.comp hint).const_mul β⁻¹).const_mul _)
      exact Integrable.of_bound
        (hQ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
        (M.costBound + M.discount * ‖v‖) (Eventually.of_forall fun a ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_riskSensitiveActionValue_le hβ v s a)
    have hae : ∀ᵐ a ∂κ s, M.riskSensitiveBellmanFun β v s ≤
        M.riskSensitiveActionValue β v s a := by
      have hmem_ae : ∀ᵐ a ∂κ s, a ∈ M.admissible s := by
        rw [ae_iff]
        have hcomp := (M.isCompact_admissible s).isClosed.measurableSet
        have h1 : κ s (M.admissible s)ᶜ = 0 := by
          rw [prob_compl_eq_one_sub hcomp, hκ s, tsub_self]
        exact h1
      filter_upwards [hmem_ae] with a ha
      exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
        (M.continuous_riskSensitiveActionValue_right β hcost_cont hker v s).continuousOn).bddBelow
        ⟨a, ha, rfl⟩
    calc M.riskSensitiveBellmanFun β v s
        = ∫ _a, M.riskSensitiveBellmanFun β v s ∂κ s := by simp
      _ ≤ ∫ a, M.riskSensitiveActionValue β v s a ∂κ s :=
          integral_mono_ae (integrable_const _) hQint hae
  have hmono_bell {v w : BoundedMeasurable S} (hvw : v ≤ w) :
      M.riskSensitiveBellmanBM hβ hcost_cont hker v ≤
        M.riskSensitiveBellmanBM hβ hcost_cont hker w := fun s ↦ by
    have hcv : ContinuousOn (M.riskSensitiveActionValue β v s) (M.admissible s) :=
      (M.continuous_riskSensitiveActionValue_right β hcost_cont hker v s).continuousOn
    have hcw : ContinuousOn (M.riskSensitiveActionValue β w s) (M.admissible s) :=
      (M.continuous_riskSensitiveActionValue_right β hcost_cont hker w s).continuousOn
    obtain ⟨aw, haw, hvalw⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) hcw
    have hmw : M.riskSensitiveBellmanFun β w s = M.riskSensitiveActionValue β w s aw :=
      (show IsLeast ((M.riskSensitiveActionValue β w s) '' M.admissible s)
          (M.riskSensitiveActionValue β w s aw) from
        ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalw hb⟩).csInf_eq
    calc M.riskSensitiveBellmanFun β v s
        ≤ M.riskSensitiveActionValue β v s aw :=
          csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv).bddBelow ⟨aw, haw, rfl⟩
      _ ≤ M.riskSensitiveActionValue β w s aw :=
          add_le_add_right (mul_le_mul_of_nonneg_left (entropicRisk_mono hβ _ hvw)
            M.discount_nonneg) _
      _ = M.riskSensitiveBellmanFun β w s := hmw.symm
  have hind' : ∀ n : ℕ, (M.riskSensitiveBellmanBM hβ hcost_cont hker)^[n] vκ ≤ vκ := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono_bell ih).trans ((hT_le vκ).trans_eq
        (M.riskSensitivePolicyOp_contracting hβ κ).fixedPoint_isFixedPt.eq)
  have ht := (M.risk_sensitive_bellman_contracting hβ hcost_cont hker).tendsto_iterate_fixedPoint
    vκ
  intro s
  have hpt : Tendsto (fun n ↦ (M.riskSensitiveBellmanBM hβ hcost_cont hker)^[n] vκ s) atTop
      (𝓝 (vstar s)) := by
    rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (((M.riskSensitiveBellmanBM hβ hcost_cont hker)^[n] vκ -
        vstar).abs_apply_le_norm s) (by
          simpa only [dist_eq_norm, vstar, riskSensitiveOptimalValueBM] using hN n hn)⟩
  exact le_of_tendsto hpt (Eventually.of_forall fun n ↦ hind' n s)

/-- **Monotonicity of optimal value in risk aversion (`14.34`).** For any `0 < β₁ ≤ β₂`:
`v*_{neutral} ≤ v*_{β₁} ≤ v*_{β₂}` pointwise on `S`.

Adapted from [howard1972] and [bauerle2014]: differs from the sources by establishing pointwise
monotonicity across `BoundedMeasurable S` over arbitrary measurable state spaces `S`. -/
@[main_result, cite bauerle2014 "Section 3, monotonicity in risk sensitivity"
  (relation := adapted)]
theorem risk_sensitive_optimal_value_mono_beta {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction) :
    M.optimalValueBM hcost_cont hker ≤
        M.riskSensitiveOptimalValueBM hβ₁ hcost_cont hker ∧
      M.riskSensitiveOptimalValueBM hβ₁ hcost_cont hker ≤
        M.riskSensitiveOptimalValueBM (lt_of_lt_of_le hβ₁ hβ) hcost_cont hker := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have hle_fixed {T₁ T₂ : BoundedMeasurable S → BoundedMeasurable S}
      (hC₁ : ContractingWith M.discount T₁) (hC₂ : ContractingWith M.discount T₂)
      (hmono₁ : ∀ {v w : BoundedMeasurable S}, v ≤ w → T₁ v ≤ T₁ w)
      (hdom : ∀ v : BoundedMeasurable S, T₁ v ≤ T₂ v) :
      hC₁.fixedPoint T₁ ≤ hC₂.fixedPoint T₂ := by
    set v₂ := hC₂.fixedPoint T₂
    have hind : ∀ n : ℕ, T₁^[n] v₂ ≤ v₂ := fun n ↦ by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hmono₁ ih).trans ((hdom v₂).trans_eq hC₂.fixedPoint_isFixedPt)
    have ht := hC₁.tendsto_iterate_fixedPoint v₂
    intro s
    have hpt : Tendsto (fun n ↦ T₁^[n] v₂ s) atTop (𝓝 (hC₁.fixedPoint T₁ s)) := by
      rw [Metric.tendsto_atTop] at ht ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := ht ε hε
      exact ⟨N, fun n hn ↦ by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt ((T₁^[n] v₂ - hC₁.fixedPoint T₁).abs_apply_le_norm s)
          (by simpa only [dist_eq_norm] using hN n hn)⟩
    exact le_of_tendsto hpt (Eventually.of_forall fun n ↦ hind n s)
  have hmono_neut {v w : BoundedMeasurable S} (hvw : v ≤ w) :
      M.bellmanOperatorBM hcost_cont hker v ≤ M.bellmanOperatorBM hcost_cont hker w := fun s ↦ by
    have hcv : ContinuousOn (M.actionValue v s) (M.admissible s) :=
      (M.continuous_actionValue_right hcost_cont hker v s).continuousOn
    have hcw : ContinuousOn (M.actionValue w s) (M.admissible s) :=
      (M.continuous_actionValue_right hcost_cont hker w s).continuousOn
    obtain ⟨aw, haw, hvalw⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) hcw
    have hmw : M.bellmanFun w s = M.actionValue w s aw :=
      (show IsLeast ((M.actionValue w s) '' M.admissible s) (M.actionValue w s aw) from
        ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalw hb⟩).csInf_eq
    calc M.bellmanFun v s ≤ M.actionValue v s aw :=
          csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv).bddBelow ⟨aw, haw, rfl⟩
      _ ≤ M.actionValue w s aw :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (integral_mono (v.integrable _) (w.integrable _) hvw) M.discount_nonneg) _
      _ = M.bellmanFun w s := hmw.symm
  have hmono_rs {β : ℝ} (hβp : 0 < β) {v w : BoundedMeasurable S} (hvw : v ≤ w) :
      M.riskSensitiveBellmanBM hβp hcost_cont hker v ≤
        M.riskSensitiveBellmanBM hβp hcost_cont hker w := fun s ↦ by
    have hcv : ContinuousOn (M.riskSensitiveActionValue β v s) (M.admissible s) :=
      (M.continuous_riskSensitiveActionValue_right β hcost_cont hker v s).continuousOn
    have hcw : ContinuousOn (M.riskSensitiveActionValue β w s) (M.admissible s) :=
      (M.continuous_riskSensitiveActionValue_right β hcost_cont hker w s).continuousOn
    obtain ⟨aw, haw, hvalw⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) hcw
    have hmw : M.riskSensitiveBellmanFun β w s = M.riskSensitiveActionValue β w s aw :=
      (show IsLeast ((M.riskSensitiveActionValue β w s) '' M.admissible s)
          (M.riskSensitiveActionValue β w s aw) from
        ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalw hb⟩).csInf_eq
    calc M.riskSensitiveBellmanFun β v s ≤ M.riskSensitiveActionValue β v s aw :=
          csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv).bddBelow ⟨aw, haw, rfl⟩
      _ ≤ M.riskSensitiveActionValue β w s aw :=
          add_le_add_right (mul_le_mul_of_nonneg_left (entropicRisk_mono hβp _ hvw)
            M.discount_nonneg) _
      _ = M.riskSensitiveBellmanFun β w s := hmw.symm
  constructor
  · refine hle_fixed (M.bellmanOperatorBM_contracting hcost_cont hker)
      (M.risk_sensitive_bellman_contracting hβ₁ hcost_cont hker) hmono_neut fun v s ↦ ?_
    have hcv : ContinuousOn (M.actionValue v s) (M.admissible s) :=
      (M.continuous_actionValue_right hcost_cont hker v s).continuousOn
    have hcr : ContinuousOn (M.riskSensitiveActionValue β₁ v s) (M.admissible s) :=
      (M.continuous_riskSensitiveActionValue_right β₁ hcost_cont hker v s).continuousOn
    obtain ⟨ar, har, hvalr⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) hcr
    have hmr : M.riskSensitiveBellmanFun β₁ v s = M.riskSensitiveActionValue β₁ v s ar :=
      (show IsLeast ((M.riskSensitiveActionValue β₁ v s) '' M.admissible s)
          (M.riskSensitiveActionValue β₁ v s ar) from
        ⟨⟨ar, har, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalr hb⟩).csInf_eq
    calc M.bellmanFun v s ≤ M.actionValue v s ar :=
          csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv).bddBelow ⟨ar, har, rfl⟩
      _ ≤ M.riskSensitiveActionValue β₁ v s ar :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (entropic_risk_sup_lipschitz_and_jensen hβ₁ _ v v).2 M.discount_nonneg) _
      _ = M.riskSensitiveBellmanFun β₁ v s := hmr.symm
  · refine hle_fixed (M.risk_sensitive_bellman_contracting hβ₁ hcost_cont hker)
      (M.risk_sensitive_bellman_contracting hβ₂ hcost_cont hker) (hmono_rs hβ₁) fun v s ↦ ?_
    have hc1 : ContinuousOn (M.riskSensitiveActionValue β₁ v s) (M.admissible s) :=
      (M.continuous_riskSensitiveActionValue_right β₁ hcost_cont hker v s).continuousOn
    have hc2 : ContinuousOn (M.riskSensitiveActionValue β₂ v s) (M.admissible s) :=
      (M.continuous_riskSensitiveActionValue_right β₂ hcost_cont hker v s).continuousOn
    obtain ⟨a2, ha2, hval2⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) hc2
    have hm2 : M.riskSensitiveBellmanFun β₂ v s = M.riskSensitiveActionValue β₂ v s a2 :=
      (show IsLeast ((M.riskSensitiveActionValue β₂ v s) '' M.admissible s)
          (M.riskSensitiveActionValue β₂ v s a2) from
        ⟨⟨a2, ha2, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hval2 hb⟩).csInf_eq
    calc M.riskSensitiveBellmanFun β₁ v s ≤ M.riskSensitiveActionValue β₁ v s a2 :=
          csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc1).bddBelow ⟨a2, ha2, rfl⟩
      _ ≤ M.riskSensitiveActionValue β₂ v s a2 :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (entropicRisk_mono_beta hβ₁ hβ _ v) M.discount_nonneg) _
      _ = M.riskSensitiveBellmanFun β₂ v s := hm2.symm

/-- **Exponential certainty-equivalent multiplicative dynamic programming recursion (`14.34`).**
For every `β > 0` and continuation value `v : BoundedMeasurable S`, exponentiating the entropic
risk-sensitive Bellman backup yields the exact multiplicative recursion
`exp(β * T_β v(s)) = min_{a ∈ Γ(s)} (exp(β * c(s, a)) * (∫ exp(β * v(s')) dP(s' | s, a))^γ)`.

Adapted from [howard1972]: differs from the source by including the discount factor `γ ∈ [0, 1)`
via the real power `(·)^γ` on arbitrary measurable state spaces `S`. -/
@[main_result, cite howard1972 "Exponential utility dynamic programming recursion"
  (relation := adapted)]
theorem risk_sensitive_certainty_equiv_recursion {β : ℝ} (hβ : 0 < β)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (v : BoundedMeasurable S) (s : S) :
    Real.exp (β * M.riskSensitiveBellmanBM hβ hcost_cont hker v s) =
      sInf ((fun a ↦ Real.exp (β * M.cost s a) *
        (∫ s', Real.exp (β * v s') ∂M.transition (s, a)) ^ (M.discount : ℝ)) ''
          M.admissible s) := by
  have hc : ContinuousOn (M.riskSensitiveActionValue β v s) (M.admissible s) :=
    (M.continuous_riskSensitiveActionValue_right β hcost_cont hker v s).continuousOn
  obtain ⟨a₀, ha₀, hmin⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hc
  have hm : M.riskSensitiveBellmanFun β v s = M.riskSensitiveActionValue β v s a₀ :=
    (show IsLeast ((M.riskSensitiveActionValue β v s) '' M.admissible s)
        (M.riskSensitiveActionValue β v s a₀) from
      ⟨⟨a₀, ha₀, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmin hb⟩).csInf_eq
  have hexp_eq (a : A) :
      Real.exp (β * M.riskSensitiveActionValue β v s a) =
        Real.exp (β * M.cost s a) *
          (∫ s', Real.exp (β * v s') ∂M.transition (s, a)) ^ (M.discount : ℝ) := by
    have hpos := integral_exp_mul_pos β (M.transition (s, a)) v
    rw [riskSensitiveActionValue, mul_add, Real.exp_add]
    congr 1
    rw [entropicRisk, show β * ((M.discount : ℝ) * (β⁻¹ *
        Real.log (∫ s', Real.exp (β * v s') ∂M.transition (s, a)))) =
      (M.discount : ℝ) * Real.log (∫ s', Real.exp (β * v s') ∂M.transition (s, a)) by
        field_simp [hβ.ne'],
      Real.rpow_def_of_pos hpos, mul_comm]
  rw [riskSensitiveBellmanBM_apply, hm, hexp_eq a₀]
  refine (show IsLeast ((fun a ↦ Real.exp (β * M.cost s a) *
        (∫ s', Real.exp (β * v s') ∂M.transition (s, a)) ^ (M.discount : ℝ)) '' M.admissible s)
      (Real.exp (β * M.cost s a₀) *
        (∫ s', Real.exp (β * v s') ∂M.transition (s, a₀)) ^ (M.discount : ℝ)) from
    ⟨⟨a₀, ha₀, rfl⟩, ?_⟩).csInf_eq.symm
  rintro _ ⟨b, hb, rfl⟩
  dsimp only
  rw [← hexp_eq a₀, ← hexp_eq b]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmin hb) hβ.le)

end RiskSensitiveMDP

end OptimizationDynamics.GeneralMDP
