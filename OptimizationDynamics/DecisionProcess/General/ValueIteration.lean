/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.ActionValue
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance

/-!
# Value iteration and Q-iteration convergence for general discounted MDPs

This module proves geometric convergence, a priori contraction bounds, a posteriori Bellman
residual error certificates, and sharp extracted greedy-policy suboptimality bounds
`V^f(μ) ≤ ∫ v* dμ + 2 γ ‖T v - v‖ / (1 - γ)` for exact value iteration and Q-iteration
on `GeneralMDP S A` in both regularity regimes:

1. **Carathéodory / setwise-continuous regime** on arbitrary measurable `S` and Polish Borel `A`
   (`BoundedMeasurable S` and `BoundedCaratheodory S A`).
2. **Weakly continuous / Feller regime** on topological `S` with measurable open sets and Polish
   Borel `A` (`S →ᵇ ℝ` and `(S × A) →ᵇ ℝ`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology
open scoped BoundedContinuousFunction NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Regime 1: Carathéodory / setwise-continuous value iteration and Q-iteration -/

section CaratheodoryVI

variable [BorelSpace A] [PolishSpace A]

/-- Value iteration on `BoundedMeasurable S` converges in supremum norm to the unique optimal
value function `M.optimalValueBM` from any bounded measurable initial value [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.3.1" (relation := generalizes)]
theorem valueIterationBM_last_iterate_convergence (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v₀ : BoundedMeasurable S) :
    Tendsto (fun k ↦ (M.bellmanOperatorBM hcost_cont hker)^[k] v₀) atTop
      (𝓝 (M.optimalValueBM hcost_cont hker)) :=
  (M.bellmanOperatorBM_contracting hcost_cont hker).tendsto_iterate_fixedPoint v₀

/-- Geometric supremum-norm error bound for value iteration on `BoundedMeasurable S`
[puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.3.1" (relation := generalizes)]
theorem valueIterationBM_error_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v₀ : BoundedMeasurable S) (k : ℕ) :
    ‖(M.bellmanOperatorBM hcost_cont hker)^[k] v₀ - M.optimalValueBM hcost_cont hker‖ ≤
      (M.discount : ℝ) ^ k * ‖v₀ - M.optimalValueBM hcost_cont hker‖ := by
  let T := M.bellmanOperatorBM hcost_cont hker
  let vstar := M.optimalValueBM hcost_cont hker
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖T^[k + 1] v₀ - vstar‖ ≤ M.discount * ‖T^[k] v₀ - vstar‖ := by
        have h := (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul (T^[k] v₀) vstar
        simpa only [iterate_succ_apply', M.optimalValueBM_fixed hcost_cont hker, dist_eq_norm,
          T, vstar] using h
      _ ≤ M.discount * ((M.discount : ℝ) ^ k * ‖v₀ - vstar‖) :=
        mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = (M.discount : ℝ) ^ (k + 1) * ‖v₀ - vstar‖ := by ring

/-- A posteriori Bellman residual error certificate for value iteration on `BoundedMeasurable S`
[puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.3.1" (relation := generalizes)]
theorem valueIterationBM_error_le_residual (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v₀ : BoundedMeasurable S) (k : ℕ) :
    ‖(M.bellmanOperatorBM hcost_cont hker)^[k] v₀ - M.optimalValueBM hcost_cont hker‖ ≤
      ‖(M.bellmanOperatorBM hcost_cont hker)^[k] v₀ -
        (M.bellmanOperatorBM hcost_cont hker)^[k + 1] v₀‖ / (1 - (M.discount : ℝ)) := by
  simpa only [dist_eq_norm, optimalValueBM] using
    (M.bellmanOperatorBM_contracting hcost_cont hker).aposteriori_dist_iterate_fixedPoint_le v₀ k

/-- **Extracted greedy-policy suboptimality bound (Puterman Theorem 6.3.3).** For any bounded
measurable value approximation `v`, measurable Berge selection extracts a deterministic admissible
policy `f : S → A` greedy with respect to `v` whose discounted return satisfies
`V^f(μ) ≤ ∫ v* dμ + 2 γ ‖T v - v‖ / (1 - γ)` for every initial probability measure `μ`
[puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.3.3" (relation := generalizes)]
theorem exists_greedy_policy_suboptimality_le_BM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.actionValue v s (f s) = M.bellmanOperatorBM hcost_cont hker v s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        M.discountedReturn (deterministicPolicy f hf) μ ≤
          ∫ s, M.optimalValueBM hcost_cont hker s ∂μ +
            2 * (M.discount : ℝ) * ‖M.bellmanOperatorBM hcost_cont hker v - v‖ /
              (1 - (M.discount : ℝ))) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  set T := M.bellmanOperatorBM hcost_cont hker
  set vstar := M.optimalValueBM hcost_cont hker
  set δ := ‖T v - v‖
  set c : ℝ := (M.discount : ℝ) * δ / (1 - (M.discount : ℝ))
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (M.actionValue_measurable_left v)
    (M.continuous_actionValue_right hcost_cont hker v)
  have hmem : ∀ s, f s ∈ M.admissible s := fun s ↦ (hmin s).1
  have hgreedy : ∀ s, M.actionValue v s (f s) = T v s := fun s ↦ (hmin s).2
  have hv_err : ‖v - vstar‖ ≤ δ / (1 - (M.discount : ℝ)) := by
    have h := (M.bellmanOperatorBM_contracting hcost_cont hker).dist_fixedPoint_le v
    simpa only [dist_eq_norm, norm_sub_rev v (M.bellmanOperatorBM hcost_cont hker v),
      optimalValueBM, T, vstar, δ] using h
  have hTv_err : ‖T v - vstar‖ ≤ c := by
    have hc : ‖T v - vstar‖ ≤ (M.discount : ℝ) * ‖v - vstar‖ := by
      have h := (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul v vstar
      simpa only [M.optimalValueBM_fixed hcost_cont hker, dist_eq_norm, T, vstar] using h
    calc
      ‖T v - vstar‖ ≤ (M.discount : ℝ) * ‖v - vstar‖ := hc
      _ ≤ (M.discount : ℝ) * (δ / (1 - (M.discount : ℝ))) :=
        mul_le_mul_of_nonneg_left hv_err M.discount_nonneg
      _ = c := by ring
  have hsub (μ : Measure S) [IsProbabilityMeasure μ] :
      M.discountedReturn (deterministicPolicy f hf) μ ≤
        ∫ s, vstar s ∂μ + 2 * (M.discount : ℝ) * δ / (1 - (M.discount : ℝ)) := by
    let w : BoundedMeasurable S := T v + BoundedMeasurable.const S c
    have hbell (s : S) :
        M.cost s (f s) + M.discount * ∫ s', w s' ∂M.transition (s, f s) ≤ w s := by
      have hTv_int : ∫ s', (T v) s' ∂M.transition (s, f s) -
          ∫ s', v s' ∂M.transition (s, f s) ≤ δ := by
        rw [← integral_sub ((T v).integrable _) (v.integrable _)]
        exact (le_abs_self _).trans ((T v - v).abs_integral_le_norm _)
      have hw_int : ∫ s', w s' ∂M.transition (s, f s) =
          ∫ s', (T v) s' ∂M.transition (s, f s) + c := by
        change ∫ s', ((T v) s' + c) ∂M.transition (s, f s) = _
        rw [integral_add ((T v).integrable _) (integrable_const _), integral_const]
        simp
      have halg : (M.discount : ℝ) * δ + (M.discount : ℝ) * c = c := by
        dsimp only [c]
        have hne := M.one_sub_discount_pos.ne'
        field_simp [hne]
        ring
      have hg : M.cost s (f s) + (M.discount : ℝ) * ∫ s', v s' ∂M.transition (s, f s) =
          T v s :=
        hgreedy s
      change _ ≤ T v s + c
      rw [hw_int]
      have hmul := mul_le_mul_of_nonneg_left hTv_int M.discount_nonneg
      linarith
    have hret_le := M.discountedReturn_deterministicPolicy_le_of_bellman_ge μ w hf hbell
    have hw_eq : ∫ s, w s ∂μ = ∫ s, T v s ∂μ + c := by
      change ∫ s, (T v s + c) ∂μ = _
      rw [integral_add ((T v).integrable μ) (integrable_const _), integral_const]
      simp
    have hTv_int_le : ∫ s, T v s ∂μ ≤ ∫ s, vstar s ∂μ + c := by
      have hdiff : ∫ s, (T v s - vstar s) ∂μ ≤ c :=
        (le_abs_self _).trans (((T v - vstar).abs_integral_le_norm μ).trans hTv_err)
      rw [integral_sub ((T v).integrable μ) (vstar.integrable μ)] at hdiff
      linarith
    have h2c : 2 * c = 2 * (M.discount : ℝ) * δ / (1 - (M.discount : ℝ)) := by
      dsimp only [c]; ring
    linarith [hret_le, hw_eq, hTv_int_le, h2c]
  exact ⟨f, hf, hmem, hgreedy, hsub⟩

/-- Q-iteration on `BoundedCaratheodory S A` converges in supremum norm to `M.optimalQBM` from any
bounded Carathéodory initialization [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, discounted action-value optimality"
  (relation := generalizes)]
theorem qIterationBM_last_iterate_convergence (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (Q₀ : BoundedCaratheodory S A) :
    Tendsto (fun k ↦ (M.qOperatorBM hcost_cont hker)^[k] Q₀) atTop
      (𝓝 (M.optimalQBM hcost_cont hker)) :=
  (M.qOperatorBM_contracting hcost_cont hker).tendsto_iterate_fixedPoint Q₀

/-- Geometric supremum-norm error bound for Q-iteration on `BoundedCaratheodory S A`
[puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, discounted action-value optimality"
  (relation := generalizes)]
theorem qIterationBM_error_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (Q₀ : BoundedCaratheodory S A) (k : ℕ) :
    ‖(M.qOperatorBM hcost_cont hker)^[k] Q₀ - M.optimalQBM hcost_cont hker‖ ≤
      (M.discount : ℝ) ^ k * ‖Q₀ - M.optimalQBM hcost_cont hker‖ := by
  let Tq := M.qOperatorBM hcost_cont hker
  let Qstar := M.optimalQBM hcost_cont hker
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖Tq^[k + 1] Q₀ - Qstar‖ ≤ M.discount * ‖Tq^[k] Q₀ - Qstar‖ := by
        have h := (M.qOperatorBM_contracting hcost_cont hker).dist_le_mul (Tq^[k] Q₀) Qstar
        simpa only [iterate_succ_apply', M.optimalQBM_fixed hcost_cont hker, dist_eq_norm,
          Tq, Qstar] using h
      _ ≤ M.discount * ((M.discount : ℝ) ^ k * ‖Q₀ - Qstar‖) :=
        mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = (M.discount : ℝ) ^ (k + 1) * ‖Q₀ - Qstar‖ := by ring

/-- A posteriori residual bound for Q-iteration on `BoundedCaratheodory S A`. -/
theorem qIterationBM_error_le_residual (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (Q₀ : BoundedCaratheodory S A) (k : ℕ) :
    ‖(M.qOperatorBM hcost_cont hker)^[k] Q₀ - M.optimalQBM hcost_cont hker‖ ≤
      ‖(M.qOperatorBM hcost_cont hker)^[k] Q₀ -
        (M.qOperatorBM hcost_cont hker)^[k + 1] Q₀‖ / (1 - (M.discount : ℝ)) := by
  simpa only [dist_eq_norm, optimalQBM] using
    (M.qOperatorBM_contracting hcost_cont hker).aposteriori_dist_iterate_fixedPoint_le Q₀ k

end CaratheodoryVI

/-! ### Regime 2: Weakly continuous / Feller value iteration and Q-iteration -/

section FellerVI

variable [TopologicalSpace S] [OpensMeasurableSpace S] [BorelSpace A] [PolishSpace A]

omit [BorelSpace A] [PolishSpace A] in
/-- Value iteration on `S →ᵇ ℝ` converges uniformly to `M.optimalValueCB` in the weakly
continuous (Feller) regime [maitra1968]. This differs from [maitra1968] by assuming continuity
rather than semicontinuity. -/
@[main_result, cite maitra1968 "Theorem 2.1" (relation := adapted)]
theorem valueIterationCB_last_iterate_convergence (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (v₀ : S →ᵇ ℝ) :
    Tendsto (fun k ↦ (M.bellmanOperatorCB hcost hker hu hl)^[k] v₀) atTop
      (𝓝 (M.optimalValueCB hcost hker hu hl)) :=
  (M.bellmanOperatorCB_contracting hcost hker hu hl).tendsto_iterate_fixedPoint v₀

omit [BorelSpace A] [PolishSpace A] in
/-- Geometric uniform error bound for Feller value iteration on `S →ᵇ ℝ` [maitra1968]. This
differs from [maitra1968] by assuming continuity rather than semicontinuity. -/
@[main_result, cite maitra1968 "Theorem 2.1" (relation := adapted)]
theorem valueIterationCB_error_le (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (v₀ : S →ᵇ ℝ) (k : ℕ) :
    ‖(M.bellmanOperatorCB hcost hker hu hl)^[k] v₀ - M.optimalValueCB hcost hker hu hl‖ ≤
      (M.discount : ℝ) ^ k * ‖v₀ - M.optimalValueCB hcost hker hu hl‖ := by
  let T := M.bellmanOperatorCB hcost hker hu hl
  let vstar := M.optimalValueCB hcost hker hu hl
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖T^[k + 1] v₀ - vstar‖ ≤ M.discount * ‖T^[k] v₀ - vstar‖ := by
        have h := (M.bellmanOperatorCB_contracting hcost hker hu hl).dist_le_mul (T^[k] v₀) vstar
        simpa only [iterate_succ_apply', M.optimalValueCB_fixed hcost hker hu hl, dist_eq_norm,
          T, vstar] using h
      _ ≤ M.discount * ((M.discount : ℝ) ^ k * ‖v₀ - vstar‖) :=
        mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = (M.discount : ℝ) ^ (k + 1) * ‖v₀ - vstar‖ := by ring

omit [BorelSpace A] [PolishSpace A] in
/-- A posteriori Bellman residual bound for Feller value iteration on `S →ᵇ ℝ`. -/
theorem valueIterationCB_error_le_residual (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (v₀ : S →ᵇ ℝ) (k : ℕ) :
    ‖(M.bellmanOperatorCB hcost hker hu hl)^[k] v₀ - M.optimalValueCB hcost hker hu hl‖ ≤
      ‖(M.bellmanOperatorCB hcost hker hu hl)^[k] v₀ -
        (M.bellmanOperatorCB hcost hker hu hl)^[k + 1] v₀‖ / (1 - (M.discount : ℝ)) := by
  simpa only [dist_eq_norm, optimalValueCB] using
    (M.bellmanOperatorCB_contracting hcost hker hu hl).aposteriori_dist_iterate_fixedPoint_le v₀ k

omit [BorelSpace A] [PolishSpace A] in
/-- Q-iteration on `(S × A) →ᵇ ℝ` converges uniformly to `M.optimalQCB` in the weakly
continuous (Feller) regime [maitra1968]. This differs from [maitra1968] by assuming continuity
rather than semicontinuity. -/
@[main_result, cite maitra1968 "Theorem 2.1" (relation := adapted)]
theorem qIterationCB_last_iterate_convergence (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (Q₀ : (S × A) →ᵇ ℝ) :
    Tendsto (fun k ↦ (M.qOperatorCB hcost hker hu hl)^[k] Q₀) atTop
      (𝓝 (M.optimalQCB hcost hker hu hl)) :=
  (M.qOperatorCB_contracting hcost hker hu hl).tendsto_iterate_fixedPoint Q₀

omit [BorelSpace A] [PolishSpace A] in
/-- Geometric uniform error bound for Feller Q-iteration on `(S × A) →ᵇ ℝ`. -/
theorem qIterationCB_error_le (hcost : Continuous (Function.uncurry M.cost))
    (hker : M.WeaklyContinuousTransition) (hu : UpperHemicontinuous M.admissible)
    (hl : LowerHemicontinuous M.admissible) (Q₀ : (S × A) →ᵇ ℝ) (k : ℕ) :
    ‖(M.qOperatorCB hcost hker hu hl)^[k] Q₀ - M.optimalQCB hcost hker hu hl‖ ≤
      (M.discount : ℝ) ^ k * ‖Q₀ - M.optimalQCB hcost hker hu hl‖ := by
  let Tq := M.qOperatorCB hcost hker hu hl
  let Qstar := M.optimalQCB hcost hker hu hl
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖Tq^[k + 1] Q₀ - Qstar‖ ≤ M.discount * ‖Tq^[k] Q₀ - Qstar‖ := by
        have h := (M.qOperatorCB_contracting hcost hker hu hl).dist_le_mul (Tq^[k] Q₀) Qstar
        simpa only [iterate_succ_apply', M.optimalQCB_fixed hcost hker hu hl, dist_eq_norm,
          Tq, Qstar] using h
      _ ≤ M.discount * ((M.discount : ℝ) ^ k * ‖Q₀ - Qstar‖) :=
        mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = (M.discount : ℝ) ^ (k + 1) * ‖Q₀ - Qstar‖ := by ring

end FellerVI

end OptimizationDynamics.GeneralMDP
