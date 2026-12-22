/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
public import OptimizationDynamics.OptimalControl.Stochastic.BSDE
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.BSDEExistence
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct

/-!
# Stochastic Maximum Principle and Adjoint Equations (`16.14`, `16.17`)

This module develops the first-order adjoint backward stochastic differential equation (`16.17`)
and the sufficient / LQ stochastic maximum principle (`16.14`) for finite-horizon controlled
Wiener SDEs (`OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE`); the necessary
convex-control maximum principle is in `NecessaryMaximumPrinciple.lean`:

* `stochasticPontryaginHamiltonian`: the stochastic Pontryagin Hamiltonian
  `H(x, u, p, q) = b(x, u) p + σ(x, u) q + ℓ(x, u)` for expected cost minimization.
* `IsStochasticAdjointSolution`: first-order linear adjoint BSDE
  `-dp_t = (b_x(X_t, u_t) p_t + σ_x(X_t, u_t) q_t + ℓ_x(X_t, u_t)) dt - q_t dW_t`,
  `p_T = g_x(X_T)`.
* `stochastic_duality_identity`: exact Itô–BSDE duality identity pairing a forward state
  variation with the adjoint `(p, q)` via `wienerItoProduct_expected_eq`.
* `existsUnique_stochastic_adjoint`: existence and uniqueness of the adjoint BSDE solution
  along any strong controlled system under `HasMartingaleRepresentation T`.
* `sufficient_stochastic_maximum_principle`: global optimality from convexity of `g` and
  convexity / minimization of the Hamiltonian `H` along the adjoint `(p, q)`.
* `lq_stochastic_adjoint_optimality`: global optimality and adjoint existence for
  linear-quadratic stochastic control from the adjoint feedback `u*_t = -(B p_t + D q_t) / R`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### 1. Predictable `L²`, Itô representation, and convergence helpers -/

private theorem neg_wienerDriftProcess_ae_trim {T : ℝ≥0}
    (β : PredictableL2 wienerMeasure wienerFiltration T) :
    (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerDriftProcess T (-β) p.1 p.2) =ᵐ[
      MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
      fun p ↦ -wienerDriftProcess T β p.1 p.2 := by
  have h_eq_pred : MeasurableSet[wienerFiltration.predictable]
      {p : ℝ≥0 × C(ℝ≥0, ℝ) |
        wienerDriftProcess T (-β) p.1 p.2 = -wienerDriftProcess T β p.1 p.2} :=
    measurableSet_eq_fun
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval (-β)).measurable
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval β).measurable.neg
  have h_eq_set : MeasurableSet {p : ℝ≥0 × C(ℝ≥0, ℝ) |
      wienerDriftProcess T (-β) p.1 p.2 = -wienerDriftProcess T β p.1 p.2} :=
    wienerFiltration.predictable_le_prod _ h_eq_pred
  refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
    h_eq_pred ((Measure.ae_prod_iff_ae_ae h_eq_set).mpr ?_)
  filter_upwards [ae_restrict_mem (μ := brownianTimeMeasure)
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))] with t ht
  exact wienerDriftProcess_neg_ae ht.2 β

/-- Every strongly predictable Wiener BSDE solution `Y` belongs to `L²` on `(0, T] × Ω`
with respect to the predictable trim measure. -/
theorem IsWienerBSDESolution.memLp_trim {T : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} (hbwd : IsWienerBSDESolution T f ξ Y Z β Y₀)
    (hYpred : IsStronglyPredictable wienerFiltration Y) :
    MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y p.1 p.2) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let Y' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    Y₀ ω - wienerDriftProcess T β t ω + wienerItoIntegralProcess T Z t ω
  have hY'_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y' p.1 p.2) 2 μ_trim := by
    refine (memLp_trim_of_ito_process T hbwd.init_meas hbwd.init_memLp (-β) Z).ae_eq ?_
    filter_upwards [neg_wienerDriftProcess_ae_trim β] with p hp
    have hp' : wienerDriftProcess T (-β) p.1 p.2 = -wienerDriftProcess T β p.1 p.2 := hp
    dsimp only [Y']; rw [hp', ← sub_eq_add_neg]
  have hY'_pred : IsStronglyPredictable wienerFiltration Y' :=
    ((isStronglyPredictable_init hbwd.init_meas).sub
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval β)).add
      (wienerItoIntegralProcess_predictable T Z)
  have hY_eq_Y' : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y' p.1 p.2) =ᵐ[μ_trim] fun p ↦ Y p.1 p.2 := by
    refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
      (measurableSet_eq_fun (hY'_pred.measurable.mono le_rfl le_rfl)
        (hYpred.measurable.mono le_rfl le_rfl)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
      Measure.quasiMeasurePreserving_snd.ae hbwd.process_eq] with p hp hω
    exact (hω p.1 hp.2).symm
  exact hY'_mem.ae_eq hY_eq_Y'

theorem quad_growth_comp_memLp {T : ℝ≥0} {φ : ℝ → ℝ → ℝ} {C : ℝ}
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_growth : ∀ x u, |φ x u| ≤ C * (1 + |x| + |u|))
    {X u : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry X))
    (hu_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry u))
    (hX_mem : MemLp (Function.uncurry X) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hu_mem : MemLp (Function.uncurry u) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration)) :
    MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ φ (X p.1 p.2) (u p.1 p.2)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
  have hC0 : 0 ≤ C := by
    have h0 := hφ_growth 0 0
    simp only [abs_zero, add_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have h_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ φ (X p.1 p.2) (u p.1 p.2)) :=
    (hφ_cont.measurable.comp (hX_sm.measurable.prodMk hu_sm.measurable)).stronglyMeasurable
  have h_bound : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      C * ((1 : ℝ) + |X p.1 p.2| + |u p.1 p.2|)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) :=
    (((memLp_const (1 : ℝ)).add hX_mem.abs).add hu_mem.abs).const_mul C
  refine h_bound.mono' h_sm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hφ_growth (X p.1 p.2) (u p.1 p.2)

theorem quad_cost_comp_integrable {T : ℝ≥0} {φ : ℝ → ℝ → ℝ} {C : ℝ}
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_growth : ∀ x u, |φ x u| ≤ C * (1 + x ^ 2 + u ^ 2))
    {X u : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry X))
    (hu_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry u))
    (hX_mem : MemLp (Function.uncurry X) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hu_mem : MemLp (Function.uncurry u) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration)) :
    Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ φ (X p.1 p.2) (u p.1 p.2))
      ((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure) := by
  have hC0 : 0 ≤ C := by
    have h0 := hφ_growth 0 0
    simp only [sq, mul_zero, add_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hX_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hX_mem
  have hu_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hu_mem
  have h_sm : StronglyMeasurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ φ (X p.1 p.2) (u p.1 p.2)) :=
    (hφ_cont.measurable.comp
      ((hX_sm.measurable.mono wienerFiltration.predictable_le_prod le_rfl).prodMk
        (hu_sm.measurable.mono wienerFiltration.predictable_le_prod le_rfl))).stronglyMeasurable
  have h_bound : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      C * ((1 : ℝ) + X p.1 p.2 ^ 2 + u p.1 p.2 ^ 2))
      ((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure) :=
    (((integrable_const (1 : ℝ)).add hX_prod.integrable_sq).add
      hu_prod.integrable_sq).const_mul C
  refine h_bound.mono' h_sm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hφ_growth (X p.1 p.2) (u p.1 p.2)

theorem controlled_state_drift_and_terminal_memLp
    {T : ℝ≥0} {U_set : Set ℝ} {P : StochasticControlProblem T U_set} {Cb : ℝ}
    (hb_cont : Continuous (Function.uncurry P.drift))
    (hb_growth : ∀ x u, |P.drift x u| ≤ Cb * (1 + |x| + |u|))
    (sys : StrongControlledSystem P) :
    ∃ G : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑G =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration]
        fun p ↦ P.drift (sys.state p.1 p.2) (sys.control.process p.1 p.2)) ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        sys.state t ω = P.x₀ + wienerDriftProcess T G t ω +
          wienerItoIntegralProcess T sys.diffusionIntegrand t ω) ∧
      MemLp (sys.state T) 2 wienerMeasure := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have hb_mem := quad_growth_comp_memLp (T := T) hb_cont hb_growth
    sys.isSolution.predictable.measurable.stronglyMeasurable
    sys.control.predictable.measurable.stronglyMeasurable
    sys.isSolution.memLp sys.control.memLp
  let G : PredictableL2 wienerMeasure wienerFiltration T := hb_mem.toLp _
  have hG_ae : ⇑G =ᵐ[μ_trim] fun p ↦ P.drift (sys.state p.1 p.2) (sys.control.process p.1 p.2) :=
    hb_mem.coeFn_toLp
  have hG_prod : ∀ᵐ p ∂((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure),
      G p = P.drift (sys.state p.1 p.2) (sys.control.process p.1 p.2) :=
    ae_of_ae_trim wienerFiltration.predictable_le_prod hG_ae
  have hG_swap : ∀ᵐ ω ∂wienerMeasure,
      ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
        G (s, ω) = P.drift (sys.state s ω) (sys.control.process s ω) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap
        (μ := wienerMeasure)
        (ν := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)).quasiMeasurePreserving.ae
        hG_prod)
  have h_dr_all := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval G
  have h_eq_ito : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      sys.state t ω = P.x₀ + wienerDriftProcess T G t ω +
        wienerItoIntegralProcess T sys.diffusionIntegrand t ω := by
    filter_upwards [sys.isSolution.equation, h_dr_all, hG_swap] with ω heq hdrall hGω t htT
    have heq' := heq t htT
    have hdr' : wienerDriftProcess T G t ω =
        ∫ s in Set.Ioc 0 t, G (s, ω) ∂brownianTimeMeasure := hdrall t htT
    have h_ioc : ∫ s in Set.Ioc 0 t, G (s, ω) ∂brownianTimeMeasure =
        ∫ s in Set.Ioc 0 t, P.drift (sys.state s ω) (sys.control.process s ω)
          ∂brownianTimeMeasure := by
      refine integral_congr_ae ?_
      have hGω' : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
          G (s, ω) = P.drift (sys.state s ω) (sys.control.process s ω) := hGω
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
      exact ae_restrict_of_ae hGω'
    change sys.state t ω = P.x₀ + wienerDriftProcess T G t ω +
      wienerItoIntegralProcess T sys.diffusionIntegrand t ω
    rw [hdr', h_ioc]
    exact heq'
  have hXT_mem : MemLp (sys.state T) 2 wienerMeasure := by
    have h0 := ((memLp_const P.x₀).add (wienerDriftProcess_memLp T G le_rfl)).add
      (wienerItoIntegralProcess_memLp T sys.diffusionIntegrand le_rfl)
    exact h0.ae_eq (h_eq_ito.mono fun ω h ↦ (h T le_rfl).symm)
  exact ⟨G, hG_ae, h_eq_ito, hXT_mem⟩

theorem expectedHorizonCost_eq_prod {T : ℝ≥0} {U_set : Set ℝ}
    {P : StochasticControlProblem T U_set} {Cℓ : ℝ}
    (hℓ_cont : Continuous (Function.uncurry P.runningCost))
    (hℓ_growth : ∀ x u, |P.runningCost x u| ≤ Cℓ * (1 + x ^ 2 + u ^ 2))
    (sys : StrongControlledSystem P) :
    expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
        sys.state sys.control.process =
      (∫ s in Set.Ioc 0 T,
        ∫ ω, P.runningCost (sys.state s ω) (sys.control.process s ω) ∂wienerMeasure
          ∂brownianTimeMeasure) +
        ∫ ω, P.terminalCost (sys.state T ω) ∂wienerMeasure := by
  have h_int := quad_cost_comp_integrable (T := T) hℓ_cont hℓ_growth
    sys.isSolution.predictable.measurable.stronglyMeasurable
    sys.control.predictable.measurable.stronglyMeasurable
    sys.isSolution.memLp sys.control.memLp
  have h_fub := integral_prod_symm
    (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ P.runningCost (sys.state p.1 p.2) (sys.control.process p.1 p.2))
    h_int
  have h_lhs := integral_prod
    (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ P.runningCost (sys.state p.1 p.2) (sys.control.process p.1 p.2))
    h_int
  have h_swap_int : (∫ ω, ∫ s in Set.Ioc 0 T,
        P.runningCost (sys.state s ω) (sys.control.process s ω) ∂brownianTimeMeasure
        ∂wienerMeasure) =
      ∫ s in Set.Ioc 0 T, ∫ ω, P.runningCost (sys.state s ω) (sys.control.process s ω)
        ∂wienerMeasure ∂brownianTimeMeasure := by
    rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl] at *
    change (∫ ω, ∫ s, P.runningCost (sys.state s ω) (sys.control.process s ω)
          ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T ∂wienerMeasure) =
        ∫ s, ∫ ω, P.runningCost (sys.state s ω) (sys.control.process s ω) ∂wienerMeasure
          ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T
    exact h_fub.symm.trans h_lhs
  dsimp only [expectedHorizonCost]
  rw [h_swap_int]

/-! ### 2. `16.17` Stochastic Pontryagin Hamiltonian, adjoint BSDE, and duality -/

/-- **16.17 Stochastic Pontryagin Hamiltonian.** For expected cost minimization
`E[∫₀ᵀ ℓ(X_t, u_t) dt + g(X_T)]`, `H(x, u, p, q) = b(x, u) p + σ(x, u) q + ℓ(x, u)`. -/
def stochasticPontryaginHamiltonian (b σ ℓ : ℝ → ℝ → ℝ) (x u p q : ℝ) : ℝ :=
  b x u * p + σ x u * q + ℓ x u

/-- **16.17 First-order stochastic adjoint equation.** `(p, q, β, p₀)` solves the linear
adjoint BSDE along the controlled pair `(sys.state, sys.control)`:
`-dp_t = (b_x(X_t, u_t) p_t + σ_x(X_t, u_t) q_t + ℓ_x(X_t, u_t)) dt - q_t dW_t`,
with terminal condition `p_T = g_x(X_T)`. -/
def IsStochasticAdjointSolution {T : ℝ≥0} {U_set : Set ℝ}
    (P : StochasticControlProblem T U_set) (b_x σ_x ℓ_x : ℝ → ℝ → ℝ) (g_x : ℝ → ℝ)
    (sys : StrongControlledSystem P)
    (p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (q β : PredictableL2 wienerMeasure wienerFiltration T)
    (p₀ : C(ℝ≥0, ℝ) → ℝ) : Prop :=
  IsWienerBSDESolution T
    (fun t ω y z ↦
      b_x (sys.state t ω) (sys.control.process t ω) * y +
        σ_x (sys.state t ω) (sys.control.process t ω) * z +
        ℓ_x (sys.state t ω) (sys.control.process t ω))
    (fun ω ↦ g_x (sys.state T ω)) p q β p₀

/-- **16.17 Existence and uniqueness of the linear adjoint BSDE ([bismut1978]).** Given bounded
continuous state derivatives `(b_x, σ_x)`, linear-growth continuous `ℓ_x, g_x, P.drift`, and
`HasMartingaleRepresentation T`, there exists a unique adjoint solution `(p, q, β, p₀)` along
any `StrongControlledSystem P`. This differs from [bismut1978] by working on predictable
`L²` spaces over `wienerFiltration` with explicit linear-growth bounds. -/
@[main_result, cite bismut1978 "Section 4, Linear adjoint BSDE well-posedness"
  (relation := adapted)]
theorem existsUnique_stochastic_adjoint {T Cb_x Cσ_x : ℝ≥0} {Cℓ_x Cg_x Cb : ℝ}
    {U_set : Set ℝ} {P : StochasticControlProblem T U_set}
    (hmrt : HasMartingaleRepresentation T)
    (b_x σ_x ℓ_x : ℝ → ℝ → ℝ) (g_x : ℝ → ℝ)
    (hbx_cont : Continuous (Function.uncurry b_x))
    (hσx_cont : Continuous (Function.uncurry σ_x))
    (hℓx_cont : Continuous (Function.uncurry ℓ_x))
    (hgx_cont : Continuous g_x)
    (hbx_bd : ∀ x u, |b_x x u| ≤ (Cb_x : ℝ))
    (hσx_bd : ∀ x u, |σ_x x u| ≤ (Cσ_x : ℝ))
    (hℓx_gr : ∀ x u, |ℓ_x x u| ≤ Cℓ_x * (1 + |x| + |u|))
    (hgx_gr : ∀ x, |g_x x| ≤ Cg_x * (1 + |x|))
    (hb_cont : Continuous (Function.uncurry P.drift))
    (hb_gr : ∀ x u, |P.drift x u| ≤ Cb * (1 + |x| + |u|))
    (sys : StrongControlledSystem P) :
    (∃ p q β p₀, IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys p q β p₀ ∧
      IsStronglyPredictable wienerFiltration p) ∧
    ∀ p₁ q₁ β₁ p₁₀ p₂ q₂ β₂ p₂₀,
      IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys p₁ q₁ β₁ p₁₀ →
      IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys p₂ q₂ β₂ p₂₀ →
      (∀ᵐ ω ∂wienerMeasure, p₁₀ ω = p₂₀ ω) ∧ q₁ = q₂ ∧ β₁ = β₂ ∧
        (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, p₁ t ω = p₂ t ω) := by
  let f_adj : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ := fun t ω y z ↦
    b_x (sys.state t ω) (sys.control.process t ω) * y +
      σ_x (sys.state t ω) (sys.control.process t ω) * z +
      ℓ_x (sys.state t ω) (sys.control.process t ω)
  let ξ_adj : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ g_x (sys.state T ω)
  have hX_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry sys.state) :=
    sys.isSolution.predictable.measurable.stronglyMeasurable
  have hu_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys.control.process) :=
    sys.control.predictable.measurable.stronglyMeasurable
  have hbx_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b_x (sys.state p.1 p.2) (sys.control.process p.1 p.2)) :=
    (hbx_cont.measurable.comp (hX_sm.measurable.prodMk hu_sm.measurable)).stronglyMeasurable
  have hσx_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ_x (sys.state p.1 p.2) (sys.control.process p.1 p.2)) :=
    (hσx_cont.measurable.comp (hX_sm.measurable.prodMk hu_sm.measurable)).stronglyMeasurable
  have hℓx_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ℓ_x (sys.state p.1 p.2) (sys.control.process p.1 p.2)) :=
    (hℓx_cont.measurable.comp (hX_sm.measurable.prodMk hu_sm.measurable)).stronglyMeasurable
  have hf_meas : ∀ y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ f_adj p.1 p.2 y z) := fun y z ↦
    ((hbx_sm.mul (stronglyMeasurable_const)).add
      (hσx_sm.mul (stronglyMeasurable_const))).add hℓx_sm
  have hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f_adj t ω y₁ z₁ - f_adj t ω y₂ z₂| ≤
        (Cb_x : ℝ) * |y₁ - y₂| + (Cσ_x : ℝ) * |z₁ - z₂| := by
    intro t ω y₁ y₂ z₁ z₂
    dsimp only [f_adj]
    have h1 : b_x (sys.state t ω) (sys.control.process t ω) * y₁ +
          σ_x (sys.state t ω) (sys.control.process t ω) * z₁ +
          ℓ_x (sys.state t ω) (sys.control.process t ω) -
        (b_x (sys.state t ω) (sys.control.process t ω) * y₂ +
          σ_x (sys.state t ω) (sys.control.process t ω) * z₂ +
          ℓ_x (sys.state t ω) (sys.control.process t ω)) =
        b_x (sys.state t ω) (sys.control.process t ω) * (y₁ - y₂) +
          σ_x (sys.state t ω) (sys.control.process t ω) * (z₁ - z₂) := by ring
    rw [h1]
    calc |b_x (sys.state t ω) (sys.control.process t ω) * (y₁ - y₂) +
            σ_x (sys.state t ω) (sys.control.process t ω) * (z₁ - z₂)|
        ≤ |b_x (sys.state t ω) (sys.control.process t ω) * (y₁ - y₂)| +
            |σ_x (sys.state t ω) (sys.control.process t ω) * (z₁ - z₂)| := abs_add_le _ _
      _ = |b_x (sys.state t ω) (sys.control.process t ω)| * |y₁ - y₂| +
            |σ_x (sys.state t ω) (sys.control.process t ω)| * |z₁ - z₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ (Cb_x : ℝ) * |y₁ - y₂| + (Cσ_x : ℝ) * |z₁ - z₂| :=
          add_le_add (mul_le_mul_of_nonneg_right (hbx_bd _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hσx_bd _ _) (abs_nonneg _))
  have hf0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f_adj p.1 p.2 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
    have h0 : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f_adj p.1 p.2 0 0) =
        fun p ↦ ℓ_x (sys.state p.1 p.2) (sys.control.process p.1 p.2) := by
      ext p; simp [f_adj]
    rw [h0]
    exact quad_growth_comp_memLp (T := T) hℓx_cont hℓx_gr hX_sm hu_sm
      sys.isSolution.memLp sys.control.memLp
  have hXT_sm : StronglyMeasurable[wienerFiltration T] (sys.state T) :=
    sys.isSolution.predictable.stronglyAdapted T
  have hξ_meas : StronglyMeasurable[wienerFiltration T] ξ_adj :=
    (hgx_cont.measurable.comp hXT_sm.measurable).stronglyMeasurable
  obtain ⟨_, _, _, hXT_mem⟩ := controlled_state_drift_and_terminal_memLp hb_cont hb_gr sys
  have hCg0 : 0 ≤ Cg_x := by
    have h0 := hgx_gr 0
    simp only [abs_zero, add_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hξ_mem : MemLp ξ_adj 2 wienerMeasure := by
    refine (((memLp_const (1 : ℝ)).add hXT_mem.abs).const_mul Cg_x).mono'
      ((hξ_meas.mono (wienerFiltration.le T)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    change |g_x (sys.state T ω)| ≤ Cg_x * (1 + |sys.state T ω|)
    exact hgx_gr (sys.state T ω)
  exact existsUnique_wiener_bsde_of_mrt hmrt hf_meas hf_lip hf0 hξ_meas hξ_mem

/-- **16.17 Stochastic duality identity.** For any Itô process
`δX_t = δx₀ + ∫₀ᵗ G_δ ds + ∫₀ᵗ H_δ dW_s` and any adjoint solution `(p, q, β, p₀)` along
`sys`, the expected product `E[p_t δX_t] - E[p₀ δx₀]` satisfies the exact adjoint integration by
parts identity on every subinterval `[0, t]`, `t ≤ T`. -/
theorem stochastic_duality_identity {T t : ℝ≥0} (htT : t ≤ T)
    {U_set : Set ℝ} {P : StochasticControlProblem T U_set}
    {b_x σ_x ℓ_x : ℝ → ℝ → ℝ} {g_x : ℝ → ℝ} {sys : StrongControlledSystem P}
    {p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {q β : PredictableL2 wienerMeasure wienerFiltration T}
    {p₀ : C(ℝ≥0, ℝ) → ℝ}
    (hadj : IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys p q β p₀)
    (hp_pred : IsStronglyPredictable wienerFiltration p)
    {δx₀ : C(ℝ≥0, ℝ) → ℝ} (hδx₀_meas : StronglyMeasurable[wienerFiltration 0] δx₀)
    (hδx₀_mem : MemLp δx₀ 2 wienerMeasure)
    (G_δ H_δ : PredictableL2 wienerMeasure wienerFiltration T)
    {δX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hδX_pred : IsStronglyPredictable wienerFiltration δX)
    (hδX_eq : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T,
      δX s ω = δx₀ ω + wienerDriftProcess T G_δ s ω + wienerItoIntegralProcess T H_δ s ω) :
    (∫ ω, δX t ω * p t ω ∂wienerMeasure) - (∫ ω, δx₀ ω * p₀ ω ∂wienerMeasure) =
      ∫ s in Set.Ioc 0 t,
        ∫ ω, (p s ω * (G_δ (s, ω) - b_x (sys.state s ω) (sys.control.process s ω) * δX s ω) +
          q (s, ω) * (H_δ (s, ω) - σ_x (sys.state s ω) (sys.control.process s ω) * δX s ω) -
          ℓ_x (sys.state s ω) (sys.control.process s ω) * δX s ω) ∂wienerMeasure
          ∂brownianTimeMeasure := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let X_mod : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    δx₀ ω + wienerDriftProcess T G_δ s ω + wienerItoIntegralProcess T H_δ s ω
  let p_mod : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    p₀ ω + wienerDriftProcess T (-β) s ω + wienerItoIntegralProcess T q s ω
  have hprod := wienerItoProduct_expected_eq htT hδx₀_meas hadj.init_meas hδx₀_mem hadj.init_memLp
    G_δ (-β) H_δ q
  dsimp only at hprod
  have hX_t_ae : δX t =ᵐ[wienerMeasure] X_mod t :=
    hδX_eq.mono fun ω h ↦ h t htT
  have hp_t_ae : p t =ᵐ[wienerMeasure] p_mod t := by
    filter_upwards [hadj.process_eq, wienerDriftProcess_neg_ae htT β] with ω hp hneg
    have hp' := hp t htT
    dsimp only [p_mod]
    rw [hneg, ← sub_eq_add_neg]
    exact hp'
  have h_lhs_eq : ∫ ω, δX t ω * p t ω ∂wienerMeasure =
      ∫ ω, X_mod t ω * p_mod t ω ∂wienerMeasure :=
    integral_congr_ae (hX_t_ae.mul hp_t_ae)
  have hX_mem : MemLp (Function.uncurry δX) 2 μ_trim := by
    refine (memLp_trim_of_ito_process T hδx₀_meas hδx₀_mem G_δ H_δ).ae_eq ?_
    refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
      (measurableSet_eq_fun
        ((((isStronglyPredictable_init hδx₀_meas).add
          (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval G_δ)).add
          (wienerItoIntegralProcess_predictable T H_δ)).measurable.mono le_rfl le_rfl)
        (hδX_pred.measurable.mono le_rfl le_rfl)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
      Measure.quasiMeasurePreserving_snd.ae hδX_eq] with z hz hω
    exact (hω z.1 hz.2).symm
  have hp_mem : MemLp (Function.uncurry p) 2 μ_trim := hadj.memLp_trim hp_pred
  have hp_mod_pred : IsStronglyPredictable wienerFiltration p_mod :=
    ((isStronglyPredictable_init hadj.init_meas).add
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval (-β))).add
      (wienerItoIntegralProcess_predictable T q)
  have hp_mod_eq_trim : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ p_mod z.1 z.2) =ᵐ[μ_trim]
      fun z ↦ p z.1 z.2 := by
    have h_neg_ae : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerDriftProcess T (-β) z.1 z.2) =ᵐ[μ_trim]
        fun z ↦ -wienerDriftProcess T β z.1 z.2 := neg_wienerDriftProcess_ae_trim β
    have h_dr :=
      MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval β
    have h_eq1 : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ p₀ z.2 - wienerDriftProcess T β z.1 z.2 +
          wienerItoIntegralProcess T q z.1 z.2) =ᵐ[μ_trim] fun z ↦ p z.1 z.2 := by
      refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
        (measurableSet_eq_fun
          ((((isStronglyPredictable_init hadj.init_meas).sub h_dr).add
            (wienerItoIntegralProcess_predictable T q)).measurable.mono le_rfl le_rfl)
          (hp_pred.measurable.mono le_rfl le_rfl)) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := brownianTimeMeasure)
          (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
        Measure.quasiMeasurePreserving_snd.ae hadj.process_eq] with z hz hω
      exact (hω z.1 hz.2).symm
    filter_upwards [h_neg_ae, h_eq1] with z hz h1
    have hz' : wienerDriftProcess T (-β) z.1 z.2 = -wienerDriftProcess T β z.1 z.2 := hz
    dsimp only [p_mod]; rw [hz', ← sub_eq_add_neg]; exact h1
  have hX_mod_eq_trim : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X_mod z.1 z.2) =ᵐ[μ_trim]
      fun z ↦ δX z.1 z.2 := by
    refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
      (measurableSet_eq_fun
        ((((isStronglyPredictable_init hδx₀_meas).add
          (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval G_δ)).add
          (wienerItoIntegralProcess_predictable T H_δ)).measurable.mono le_rfl le_rfl)
        (hδX_pred.measurable.mono le_rfl le_rfl)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
      Measure.quasiMeasurePreserving_snd.ae hδX_eq] with z hz hω
    exact (hω z.1 hz.2).symm
  have h_rhs_trim : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        X_mod z.1 z.2 * (-β) z + p_mod z.1 z.2 * G_δ z + H_δ z * q z) =ᵐ[μ_trim]
      fun z ↦ p z.1 z.2 * (G_δ z - b_x (sys.state z.1 z.2) (sys.control.process z.1 z.2) *
          δX z.1 z.2) +
        q z * (H_δ z - σ_x (sys.state z.1 z.2) (sys.control.process z.1 z.2) * δX z.1 z.2) -
        ℓ_x (sys.state z.1 z.2) (sys.control.process z.1 z.2) * δX z.1 z.2 := by
    filter_upwards [hX_mod_eq_trim, hp_mod_eq_trim, hadj.driver_ae,
        Lp.coeFn_neg (β : Lp ℝ 2 μ_trim)]
      with z hX hp hβ hnegβ
    have hX' : X_mod z.1 z.2 = δX z.1 z.2 := hX
    have hp' : p_mod z.1 z.2 = p z.1 z.2 := hp
    have hβ' : β z = b_x (sys.state z.1 z.2) (sys.control.process z.1 z.2) * p z.1 z.2 +
        σ_x (sys.state z.1 z.2) (sys.control.process z.1 z.2) * q z +
        ℓ_x (sys.state z.1 z.2) (sys.control.process z.1 z.2) := hβ
    have hnegβ' : (-β) z = -β z := hnegβ
    rw [hX', hp', hnegβ', hβ']
    ring
  have h_prod_ae := ae_of_ae_trim wienerFiltration.predictable_le_prod h_rhs_trim
  have h_swap := Measure.ae_ae_of_ae_prod h_prod_ae
  have h_rhs_eq : (∫ s in Set.Ioc 0 t,
        ∫ ω, (X_mod s ω * (-β) (s, ω) + p_mod s ω * G_δ (s, ω) + H_δ (s, ω) * q (s, ω))
          ∂wienerMeasure ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 t,
        ∫ ω, (p s ω * (G_δ (s, ω) - b_x (sys.state s ω) (sys.control.process s ω) * δX s ω) +
          q (s, ω) * (H_δ (s, ω) - σ_x (sys.state s ω) (sys.control.process s ω) * δX s ω) -
          ℓ_x (sys.state s ω) (sys.control.process s ω) * δX s ω) ∂wienerMeasure
          ∂brownianTimeMeasure := by
    let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
    have h_res : brownianTimeMeasure.restrict (Set.Ioc 0 t) = μT.restrict (Set.Ioc 0 t) :=
      (MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT).symm
    change (∫ s, ∫ ω, (X_mod s ω * (-β) (s, ω) + p_mod s ω * G_δ (s, ω) + H_δ (s, ω) * q (s, ω))
          ∂wienerMeasure ∂(brownianTimeMeasure.restrict (Set.Ioc 0 t))) =
        ∫ s, ∫ ω, (p s ω * (G_δ (s, ω) - b_x (sys.state s ω) (sys.control.process s ω) * δX s ω) +
          q (s, ω) * (H_δ (s, ω) - σ_x (sys.state s ω) (sys.control.process s ω) * δX s ω) -
          ℓ_x (sys.state s ω) (sys.control.process s ω) * δX s ω) ∂wienerMeasure
          ∂(brownianTimeMeasure.restrict (Set.Ioc 0 t))
    rw [h_res]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h_swap] with s hs
    exact integral_congr_ae hs
  rw [h_lhs_eq, hprod, h_rhs_eq]

/-- **16.17 Stochastic difference duality identity.** Subtracting `stochastic_duality_identity`
for two Itô processes `X₁, X₂` with identical initial value `x₀` yields the exact pairing of
`X₁ - X₂` with the adjoint `(p, q)` without requiring pathwise difference equality. -/
theorem stochastic_duality_diff_identity {T t : ℝ≥0} (htT : t ≤ T)
    {U_set : Set ℝ} {P : StochasticControlProblem T U_set}
    {b_x σ_x ℓ_x : ℝ → ℝ → ℝ} {g_x : ℝ → ℝ} {sys_opt : StrongControlledSystem P}
    {p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {q β : PredictableL2 wienerMeasure wienerFiltration T}
    {p₀ : C(ℝ≥0, ℝ) → ℝ}
    (hadj : IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys_opt p q β p₀)
    (hp_pred : IsStronglyPredictable wienerFiltration p)
    (hbx_cont : Continuous (Function.uncurry b_x))
    (hσx_cont : Continuous (Function.uncurry σ_x))
    (hℓx_cont : Continuous (Function.uncurry ℓ_x))
    {Cb_x Cσ_x Cℓ_x : ℝ}
    (hbx_bd : ∀ x u, |b_x x u| ≤ Cb_x)
    (hσx_bd : ∀ x u, |σ_x x u| ≤ Cσ_x)
    (hℓx_gr : ∀ x u, |ℓ_x x u| ≤ Cℓ_x * (1 + |x| + |u|))
    {x₀ : ℝ}
    (G₁ G₂ H₁ H₂ : PredictableL2 wienerMeasure wienerFiltration T)
    {X₁ X₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX₁_pred : IsStronglyPredictable wienerFiltration X₁)
    (hX₂_pred : IsStronglyPredictable wienerFiltration X₂)
    (hX₁_eq : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T,
      X₁ s ω = x₀ + wienerDriftProcess T G₁ s ω + wienerItoIntegralProcess T H₁ s ω)
    (hX₂_eq : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T,
      X₂ s ω = x₀ + wienerDriftProcess T G₂ s ω + wienerItoIntegralProcess T H₂ s ω) :
    ∫ ω, (X₁ t ω - X₂ t ω) * p t ω ∂wienerMeasure =
      ∫ s in Set.Ioc 0 t,
        ∫ ω, (p s ω * ((G₁ - G₂) (s, ω) -
            b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω)) +
          q (s, ω) * ((H₁ - H₂) (s, ω) -
            σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω)) -
          ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω))
          ∂wienerMeasure ∂brownianTimeMeasure := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have hd1 := stochastic_duality_identity htT hadj hp_pred
    stronglyMeasurable_const (memLp_const x₀) G₁ H₁ hX₁_pred hX₁_eq
  have hd2 := stochastic_duality_identity htT hadj hp_pred
    stronglyMeasurable_const (memLp_const x₀) G₂ H₂ hX₂_pred hX₂_eq
  have hX₁_t : MemLp (X₁ t) 2 wienerMeasure :=
    (((memLp_const x₀).add (wienerDriftProcess_memLp T G₁ htT)).add
      (wienerItoIntegralProcess_memLp T H₁ htT)).ae_eq (hX₁_eq.mono fun ω h ↦ (h t htT).symm)
  have hX₂_t : MemLp (X₂ t) 2 wienerMeasure :=
    (((memLp_const x₀).add (wienerDriftProcess_memLp T G₂ htT)).add
      (wienerItoIntegralProcess_memLp T H₂ htT)).ae_eq (hX₂_eq.mono fun ω h ↦ (h t htT).symm)
  have hp_t : MemLp (p t) 2 wienerMeasure :=
    ((hadj.init_memLp.sub (wienerDriftProcess_memLp T β htT)).add
      (wienerItoIntegralProcess_memLp T q htT)).ae_eq
      (hadj.process_eq.mono fun ω h ↦ (h t htT).symm)
  have h_lhs_sub : ∫ ω, (X₁ t ω - X₂ t ω) * p t ω ∂wienerMeasure =
      (∫ ω, X₁ t ω * p t ω ∂wienerMeasure) - ∫ ω, X₂ t ω * p t ω ∂wienerMeasure := by
    trans ∫ ω, (X₁ t ω * p t ω - X₂ t ω * p t ω) ∂wienerMeasure
    · exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    · exact integral_sub (hX₁_t.integrable_mul hp_t) (hX₂_t.integrable_mul hp_t)
  have mem_from_eq : ∀ {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
      (G H : PredictableL2 wienerMeasure wienerFiltration T),
      IsStronglyPredictable wienerFiltration X →
      (∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T,
        X s ω = x₀ + wienerDriftProcess T G s ω + wienerItoIntegralProcess T H s ω) →
      MemLp (Function.uncurry X) 2 μ_trim := by
    intro X G H hXp hXe
    refine (memLp_trim_of_ito_process T stronglyMeasurable_const (memLp_const x₀) G H).ae_eq ?_
    refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
      (measurableSet_eq_fun
        ((((isStronglyPredictable_init stronglyMeasurable_const).add
          (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
            T ContinuousMap.measurable_eval G)).add
          (wienerItoIntegralProcess_predictable T H)).measurable.mono le_rfl le_rfl)
        (hXp.measurable.mono le_rfl le_rfl)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
      Measure.quasiMeasurePreserving_snd.ae hXe] with z hz hω
    exact (hω z.1 hz.2).symm
  have hX₁_mem := mem_from_eq G₁ H₁ hX₁_pred hX₁_eq
  have hX₂_mem := mem_from_eq G₂ H₂ hX₂_pred hX₂_eq
  have hp_mem := hadj.memLp_trim hp_pred
  have hX_opt_sm := sys_opt.isSolution.predictable.measurable.stronglyMeasurable
  have hu_opt_sm := sys_opt.control.predictable.measurable.stronglyMeasurable
  have int_from_side : ∀ {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
      (G H : PredictableL2 wienerMeasure wienerFiltration T),
      IsStronglyPredictable wienerFiltration X → MemLp (Function.uncurry X) 2 μ_trim →
      Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        p z.1 z.2 * (G z - b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
            X z.1 z.2) +
          q z * (H z - σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
            X z.1 z.2) -
          ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * X z.1 z.2)
        (μT.prod wienerMeasure) := by
    intro X G H hXp hXm
    have hCb0 : 0 ≤ Cb_x := (abs_nonneg _).trans (hbx_bd 0 0)
    have hCσ0 : 0 ≤ Cσ_x := (abs_nonneg _).trans (hσx_bd 0 0)
    have hbx_m : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * X z.1 z.2) 2 μ_trim :=
      (hXm.abs.const_mul Cb_x).mono'
        (((hbx_cont.measurable.comp (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
          hXp.measurable).stronglyMeasurable.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hbx_bd _ _) (abs_nonneg _))
    have hσx_m : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * X z.1 z.2) 2 μ_trim :=
      (hXm.abs.const_mul Cσ_x).mono'
        (((hσx_cont.measurable.comp (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
          hXp.measurable).stronglyMeasurable.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hσx_bd _ _) (abs_nonneg _))
    have hℓx_m := quad_growth_comp_memLp hℓx_cont hℓx_gr hX_opt_sm hu_opt_sm
      sys_opt.isSolution.memLp sys_opt.control.memLp
    have hp1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod hp_mem).integrable_mul
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod ((Lp.memLp G).sub hbx_m))
    have hp2 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp q)).integrable_mul
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod ((Lp.memLp H).sub hσx_m))
    have hp3 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod hℓx_m).integrable_mul
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod hXm)
    exact (hp1.add hp2).sub hp3
  have hprod1 := int_from_side G₁ H₁ hX₁_pred hX₁_mem
  have hprod2 := int_from_side G₂ H₂ hX₂_pred hX₂_mem
  have hint1 := hprod1.integral_prod_left.mono_measure
    (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
  have hint2 := hprod2.integral_prod_left.mono_measure
    (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
  have h_rhs_sub : (∫ s in Set.Ioc 0 t,
        ∫ ω, (p s ω * (G₁ (s, ω) - b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω) +
          q (s, ω) * (H₁ (s, ω) - σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω) -
          ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω)
          ∂wienerMeasure ∂brownianTimeMeasure) -
      (∫ s in Set.Ioc 0 t,
        ∫ ω, (p s ω * (G₂ (s, ω) - b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω) +
          q (s, ω) * (H₂ (s, ω) - σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω) -
          ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω)
          ∂wienerMeasure ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 t,
        ∫ ω, (p s ω * ((G₁ - G₂) (s, ω) -
            b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω)) +
          q (s, ω) * ((H₁ - H₂) (s, ω) -
            σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω)) -
          ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω))
          ∂wienerMeasure ∂brownianTimeMeasure := by
    have h_res : brownianTimeMeasure.restrict (Set.Ioc 0 t) = μT.restrict (Set.Ioc 0 t) :=
      (MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT).symm
    rw [← integral_sub hint1 hint2]
    change (∫ s,
          (∫ ω, (p s ω * (G₁ (s, ω) -
              b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω) +
            q (s, ω) * (H₁ (s, ω) -
              σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω) -
            ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω) ∂wienerMeasure -
          ∫ ω, (p s ω * (G₂ (s, ω) -
              b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω) +
            q (s, ω) * (H₂ (s, ω) -
              σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω) -
            ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω) ∂wienerMeasure)
          ∂(brownianTimeMeasure.restrict (Set.Ioc 0 t))) =
        ∫ s, ∫ ω, (p s ω * ((G₁ - G₂) (s, ω) -
            b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω)) +
          q (s, ω) * ((H₁ - H₂) (s, ω) -
            σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω)) -
          ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * (X₁ s ω - X₂ s ω))
          ∂wienerMeasure ∂(brownianTimeMeasure.restrict (Set.Ioc 0 t))
    rw [h_res]
    have h_ae1 := ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub G₁ G₂)
    have h_ae2 := ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub H₁ H₂)
    have h_sw1 := Measure.ae_ae_of_ae_prod h_ae1
    have h_sw2 := Measure.ae_ae_of_ae_prod h_ae2
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h_sw1, ae_restrict_of_ae h_sw2,
      ae_restrict_of_ae hprod1.prod_right_ae, ae_restrict_of_ae hprod2.prod_right_ae]
      with s hs1 hs2 hi1 hi2
    trans ∫ ω, ((p s ω * (G₁ (s, ω) -
          b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω) +
        q (s, ω) * (H₁ (s, ω) -
          σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω) -
        ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₁ s ω) -
        (p s ω * (G₂ (s, ω) -
          b_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω) +
        q (s, ω) * (H₂ (s, ω) -
          σ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω) -
        ℓ_x (sys_opt.state s ω) (sys_opt.control.process s ω) * X₂ s ω)) ∂wienerMeasure
    · exact (integral_sub hi1 hi2).symm
    · refine integral_congr_ae ?_
      filter_upwards [hs1, hs2] with ω hG hH
      have hG' : (G₁ - G₂) (s, ω) = G₁ (s, ω) - G₂ (s, ω) := hG
      have hH' : (H₁ - H₂) (s, ω) = H₁ (s, ω) - H₂ (s, ω) := hH
      rw [hG', hH']; ring
  linarith [hd1, hd2, h_lhs_sub, h_rhs_sub]

/-! ### 3. `16.14` Sufficient Stochastic Maximum Principle -/

/-- **16.14 Sufficient Stochastic Maximum Principle ([yongzhou1999]).** Let `(p, q, β, p₀)` be an
adjoint BSDE solution along `sys_opt : StrongControlledSystem P`. If `P.terminalCost` is convex at
`sys_opt.state T` and the Hamiltonian `(x, u) ↦ H(x, u, p, q)` satisfies the first-order
convexity/minimality bound against `sys_opt` on `(0, T] × Ω`, then `sys_opt` minimizes the
expected finite-horizon cost over all `StrongControlledSystem P`. This differs from
[yongzhou1999] by formulating convexity directly at the `L²` predictable BSDE level. -/
@[main_result, cite yongzhou1999 "Chapter 3, Theorem 5.2, Sufficient Stochastic Maximum Principle"
  (relation := adapted)]
theorem sufficient_stochastic_maximum_principle
    {T : ℝ≥0} {U_set : Set ℝ} {P : StochasticControlProblem T U_set}
    {Cb Cℓ Cg : ℝ}
    (hb_cont : Continuous (Function.uncurry P.drift))
    (hb_gr : ∀ x u, |P.drift x u| ≤ Cb * (1 + |x| + |u|))
    (hℓ_cont : Continuous (Function.uncurry P.runningCost))
    (hℓ_gr : ∀ x u, |P.runningCost x u| ≤ Cℓ * (1 + x ^ 2 + u ^ 2))
    (hg_cont : Continuous P.terminalCost)
    (hg_gr : ∀ x, |P.terminalCost x| ≤ Cg * (1 + x ^ 2))
    (b_x σ_x ℓ_x : ℝ → ℝ → ℝ) (g_x : ℝ → ℝ)
    (hbx_cont : Continuous (Function.uncurry b_x))
    (hσx_cont : Continuous (Function.uncurry σ_x))
    (hℓx_cont : Continuous (Function.uncurry ℓ_x))
    {Cb_x Cσ_x Cℓ_x : ℝ}
    (hbx_bd : ∀ x u, |b_x x u| ≤ Cb_x)
    (hσx_bd : ∀ x u, |σ_x x u| ≤ Cσ_x)
    (hℓx_gr : ∀ x u, |ℓ_x x u| ≤ Cℓ_x * (1 + |x| + |u|))
    (sys_opt : StrongControlledSystem P)
    {p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {q β : PredictableL2 wienerMeasure wienerFiltration T}
    {p₀ : C(ℝ≥0, ℝ) → ℝ}
    (hadj : IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys_opt p q β p₀)
    (hp_pred : IsStronglyPredictable wienerFiltration p)
    (hg_conv : ∀ x y, P.terminalCost x - P.terminalCost y ≥ g_x y * (x - y))
    (hH_conv : ∀ᵐ z ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration),
      ∀ x, ∀ u ∈ U_set,
        stochasticPontryaginHamiltonian P.drift P.diffusion P.runningCost x u (p z.1 z.2) (q z) -
          stochasticPontryaginHamiltonian P.drift P.diffusion P.runningCost
            (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) (p z.1 z.2) (q z) ≥
          (b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
            σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
            ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) *
            (x - sys_opt.state z.1 z.2))
    (sys : StrongControlledSystem P) :
    expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
        sys_opt.state sys_opt.control.process ≤
      expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
        sys.state sys.control.process := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  obtain ⟨G_opt, hG_opt_ae, h_opt_ito, hXT_opt_mem⟩ :=
    controlled_state_drift_and_terminal_memLp hb_cont hb_gr sys_opt
  obtain ⟨G, hG_ae, h_ito, hXT_mem⟩ :=
    controlled_state_drift_and_terminal_memLp hb_cont hb_gr sys
  let δX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦ sys.state s ω - sys_opt.state s ω
  have hδX_pred : IsStronglyPredictable wienerFiltration δX :=
    sys.isSolution.predictable.sub sys_opt.isSolution.predictable
  have hdual := stochastic_duality_diff_identity le_rfl hadj hp_pred
    hbx_cont hσx_cont hℓx_cont hbx_bd hσx_bd hℓx_gr G G_opt
    sys.diffusionIntegrand sys_opt.diffusionIntegrand
    sys.isSolution.predictable sys_opt.isSolution.predictable h_ito h_opt_ito
  have hXT_g_int : Integrable (fun ω ↦ P.terminalCost (sys.state T ω)) wienerMeasure := by
    have hCg0 : 0 ≤ Cg := by
      have h0 := hg_gr 0; simp only [sq, mul_zero, add_zero, mul_one] at h0
      exact (abs_nonneg _).trans h0
    refine (((integrable_const (1 : ℝ)).add hXT_mem.integrable_sq).const_mul Cg).mono'
      ((hg_cont.measurable.comp (sys.isSolution.predictable.stronglyAdapted T).measurable).mono
        (wienerFiltration.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_gr (sys.state T ω))
  have hXT_opt_g_int :
      Integrable (fun ω ↦ P.terminalCost (sys_opt.state T ω)) wienerMeasure := by
    have hCg0 : 0 ≤ Cg := by
      have h0 := hg_gr 0; simp only [sq, mul_zero, add_zero, mul_one] at h0
      exact (abs_nonneg _).trans h0
    refine (((integrable_const (1 : ℝ)).add hXT_opt_mem.integrable_sq).const_mul Cg).mono'
      ((hg_cont.measurable.comp
        (sys_opt.isSolution.predictable.stronglyAdapted T).measurable).mono
        (wienerFiltration.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_gr (sys_opt.state T ω))
  have h_gx_mem : MemLp (fun ω ↦ g_x (sys_opt.state T ω)) 2 wienerMeasure := by
    have h_eqp : (fun ω ↦ p₀ ω - wienerDriftProcess T β T ω +
        wienerItoIntegralProcess T q T ω) =ᵐ[wienerMeasure] p T :=
      hadj.process_eq.mono fun ω h ↦ (h T le_rfl).symm
    exact ((hadj.init_memLp.sub (wienerDriftProcess_memLp T β le_rfl)).add
      (wienerItoIntegralProcess_memLp T q le_rfl)).ae_eq (h_eqp.trans hadj.terminal_ae)
  have h_term_dual : ∫ ω, g_x (sys_opt.state T ω) * δX T ω ∂wienerMeasure =
      ∫ ω, δX T ω * p T ω ∂wienerMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hadj.terminal_ae] with ω hT
    have hT' : p T ω = g_x (sys_opt.state T ω) := hT
    rw [hT', mul_comm]
  have h_term_le : ∫ ω, g_x (sys_opt.state T ω) * δX T ω ∂wienerMeasure ≤
      (∫ ω, P.terminalCost (sys.state T ω) ∂wienerMeasure) -
        ∫ ω, P.terminalCost (sys_opt.state T ω) ∂wienerMeasure := by
    rw [← integral_sub hXT_g_int hXT_opt_g_int]
    refine integral_mono_ae
      ((h_gx_mem.integrable_mul (hXT_mem.sub hXT_opt_mem)))
      (hXT_g_int.sub hXT_opt_g_int)
      (ae_of_all _ fun ω ↦ hg_conv (sys.state T ω) (sys_opt.state T ω))
  have h_ell_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2))
      (μT.prod wienerMeasure) :=
    quad_cost_comp_integrable hℓ_cont hℓ_gr
      sys.isSolution.predictable.measurable.stronglyMeasurable
      sys.control.predictable.measurable.stronglyMeasurable
      sys.isSolution.memLp sys.control.memLp
  have h_ell_opt_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
      (μT.prod wienerMeasure) :=
    quad_cost_comp_integrable hℓ_cont hℓ_gr
      sys_opt.isSolution.predictable.measurable.stronglyMeasurable
      sys_opt.control.predictable.measurable.stronglyMeasurable
      sys_opt.isSolution.memLp sys_opt.control.memLp
  have hp_mem := hadj.memLp_trim hp_pred
  have hX_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry sys.state) :=
    sys.isSolution.predictable.measurable.stronglyMeasurable
  have hu_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys.control.process) :=
    sys.control.predictable.measurable.stronglyMeasurable
  have hX_opt_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys_opt.state) :=
    sys_opt.isSolution.predictable.measurable.stronglyMeasurable
  have hu_opt_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys_opt.control.process) :=
    sys_opt.control.predictable.measurable.stronglyMeasurable
  have hbx_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
        δX z.1 z.2) 2 μ_trim := by
    have hCb0 : 0 ≤ Cb_x := (abs_nonneg _).trans (hbx_bd 0 0)
    have hsm : StronglyMeasurable[wienerFiltration.predictable] (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) :=
      ((hbx_cont.measurable.comp (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
        hδX_pred.measurable).stronglyMeasurable
    refine ((sys.isSolution.memLp.sub sys_opt.isSolution.memLp).abs.const_mul Cb_x).mono'
      hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbx_bd _ _) (abs_nonneg _))
  have hσx_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
        δX z.1 z.2) 2 μ_trim := by
    have hCσ0 : 0 ≤ Cσ_x := (abs_nonneg _).trans (hσx_bd 0 0)
    have hsm : StronglyMeasurable[wienerFiltration.predictable] (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) :=
      ((hσx_cont.measurable.comp (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
        hδX_pred.measurable).stronglyMeasurable
    refine ((sys.isSolution.memLp.sub sys_opt.isSolution.memLp).abs.const_mul Cσ_x).mono'
      hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hσx_bd _ _) (abs_nonneg _))
  have hℓx_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) 2 μ_trim :=
    quad_growth_comp_memLp hℓx_cont hℓx_gr hX_opt_sm hu_opt_sm
      sys_opt.isSolution.memLp sys_opt.control.memLp
  have h_int_d : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        p z.1 z.2 * ((G - G_opt) z -
          b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) +
        q z * ((sys.diffusionIntegrand - sys_opt.diffusionIntegrand) z -
          σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) -
        ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2)
      (μT.prod wienerMeasure) := by
    have h1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod hp_mem).integrable_mul
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        ((Lp.memLp (G - G_opt)).sub hbx_mem))
    have h2 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp q)).integrable_mul
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        ((Lp.memLp (sys.diffusionIntegrand - sys_opt.diffusionIntegrand)).sub hσx_mem))
    have h3 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod hℓx_mem).integrable_mul
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (sys.isSolution.memLp.sub sys_opt.isSolution.memLp))
    exact (h1.add h2).sub h3
  have h_nonneg_trim : (0 : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) ≤ᵐ[μ_trim] fun z ↦
      (P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2) -
        P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) +
      (p z.1 z.2 * ((G - G_opt) z -
          b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) +
        q z * ((sys.diffusionIntegrand - sys_opt.diffusionIntegrand) z -
          σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) -
        ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) := by
    filter_upwards [hH_conv, hG_ae, hG_opt_ae, sys.isSolution.diffusion,
      sys_opt.isSolution.diffusion, Lp.coeFn_sub G G_opt,
      Lp.coeFn_sub sys.diffusionIntegrand sys_opt.diffusionIntegrand]
      with z hz hGz hGoz hHz hHoz hGd hHd
    have hGd' : (G - G_opt) z = G z - G_opt z := hGd
    have hHd' : (sys.diffusionIntegrand - sys_opt.diffusionIntegrand) z =
        sys.diffusionIntegrand z - sys_opt.diffusionIntegrand z := hHd
    have hHz' : (sys.diffusionIntegrand : PredictableL2 wienerMeasure wienerFiltration T) z =
        P.diffusion (sys.state z.1 z.2) (sys.control.process z.1 z.2) := hHz
    have hHoz' : (sys_opt.diffusionIntegrand : PredictableL2 wienerMeasure wienerFiltration T) z =
        P.diffusion (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) := hHoz
    have h_pt := hz (sys.state z.1 z.2) (sys.control.process z.1 z.2)
      (sys.control.mem_constraint z.1 z.2)
    dsimp only [stochasticPontryaginHamiltonian] at h_pt
    have h_alg :
        (P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2) -
          P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) +
        (p z.1 z.2 * ((G - G_opt) z -
            b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) +
          q z * ((sys.diffusionIntegrand - sys_opt.diffusionIntegrand) z -
            σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) -
          ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) =
        (P.drift (sys.state z.1 z.2) (sys.control.process z.1 z.2) * p z.1 z.2 +
          P.diffusion (sys.state z.1 z.2) (sys.control.process z.1 z.2) * q z +
          P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2) -
          (P.drift (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
            P.diffusion (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
            P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))) -
        (b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
          σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
          ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) *
          (sys.state z.1 z.2 - sys_opt.state z.1 z.2) := by
      rw [hGd', hHd', hGz, hGoz, hHz', hHoz']
      dsimp only [δX]; ring
    rw [h_alg]
    exact sub_nonneg.mpr h_pt
  have h_int_nonneg : 0 ≤ ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
      ((P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2) -
          P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) +
        (p z.1 z.2 * ((G - G_opt) z -
            b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) +
          q z * ((sys.diffusionIntegrand - sys_opt.diffusionIntegrand) z -
            σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) -
          ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2))
      ∂(μT.prod wienerMeasure) :=
    integral_nonneg_of_ae (ae_of_ae_trim wienerFiltration.predictable_le_prod h_nonneg_trim)
  have h_dual_prod : ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
      (p z.1 z.2 * ((G - G_opt) z -
          b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) +
        q z * ((sys.diffusionIntegrand - sys_opt.diffusionIntegrand) z -
          σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) -
        ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2)
      ∂(μT.prod wienerMeasure) =
      ∫ ω, g_x (sys_opt.state T ω) * δX T ω ∂wienerMeasure := by
    rw [integral_prod _ h_int_d, h_term_dual]
    exact hdual.symm
  have h_prod_split : ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
      ((P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2) -
          P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) +
        (p z.1 z.2 * ((G - G_opt) z -
            b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) +
          q z * ((sys.diffusionIntegrand - sys_opt.diffusionIntegrand) z -
            σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2) -
          ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX z.1 z.2))
      ∂(μT.prod wienerMeasure) =
      ((∫ s in Set.Ioc 0 T, ∫ ω, P.runningCost (sys.state s ω) (sys.control.process s ω)
          ∂wienerMeasure ∂brownianTimeMeasure) -
        ∫ s in Set.Ioc 0 T, ∫ ω, P.runningCost (sys_opt.state s ω) (sys_opt.control.process s ω)
          ∂wienerMeasure ∂brownianTimeMeasure) +
        ∫ ω, g_x (sys_opt.state T ω) * δX T ω ∂wienerMeasure := by
    have h_ell_sub : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2) -
          P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
        (μT.prod wienerMeasure) := h_ell_int.sub h_ell_opt_int
    rw [integral_add h_ell_sub h_int_d, h_dual_prod]
    congr 1
    rw [show (∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
          (P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2) -
            P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
          ∂(μT.prod wienerMeasure)) =
        (∫ z : ℝ≥0 × C(ℝ≥0, ℝ), P.runningCost (sys.state z.1 z.2) (sys.control.process z.1 z.2)
          ∂(μT.prod wienerMeasure)) -
        ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
          P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)
          ∂(μT.prod wienerMeasure) from integral_sub h_ell_int h_ell_opt_int]
    rw [integral_prod _ h_ell_int, integral_prod _ h_ell_opt_int]
    rfl
  rw [expectedHorizonCost_eq_prod hℓ_cont hℓ_gr sys_opt,
    expectedHorizonCost_eq_prod hℓ_cont hℓ_gr sys]
  linarith [h_int_nonneg, h_prod_split, h_term_le]

/-! ### 4. Linear-Quadratic (`LQ`) stochastic adjoint optimality (`16.14`, `16.17`) -/

/-- **LQ stochastic adjoint existence and uniqueness (`16.17`).** For the linear-quadratic
stochastic control problem `dX_t = (A X_t + B u_t) dt + (C X_t + D u_t) dW_t`,
`ℓ(x, u) = (1/2)(Q x² + R u²)`, `g(x) = (1/2) G x²`, under `HasMartingaleRepresentation T`,
there exists a unique strongly predictable adjoint BSDE solution `(p, q, β, p₀)` along any
strong controlled system. -/
theorem lq_stochastic_adjoint_exists {T : ℝ≥0} (hmrt : HasMartingaleRepresentation T)
    (A B C D : ℝ) (Q R G : ℝ≥0) (x₀ : ℝ)
    (sys : StrongControlledSystem
      (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
        fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)) :
    (∃ p q β p₀, IsStochasticAdjointSolution
        (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
          fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
          fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)
        (fun _ _ ↦ A) (fun _ _ ↦ C) (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x)
        sys p q β p₀ ∧ IsStronglyPredictable wienerFiltration p) ∧
    ∀ p₁ q₁ β₁ p₁₀ p₂ q₂ β₂ p₂₀,
      IsStochasticAdjointSolution
        (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
          fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
          fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)
        (fun _ _ ↦ A) (fun _ _ ↦ C)
        (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x) sys p₁ q₁ β₁ p₁₀ →
      IsStochasticAdjointSolution
        (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
          fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
          fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)
        (fun _ _ ↦ A) (fun _ _ ↦ C)
        (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x) sys p₂ q₂ β₂ p₂₀ →
      (∀ᵐ ω ∂wienerMeasure, p₁₀ ω = p₂₀ ω) ∧ q₁ = q₂ ∧ β₁ = β₂ ∧
        (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, p₁ t ω = p₂ t ω) := by
  let Cb_x : ℝ≥0 := ⟨|A|, abs_nonneg A⟩
  let Cσ_x : ℝ≥0 := ⟨|C|, abs_nonneg C⟩
  exact existsUnique_stochastic_adjoint (Cb_x := Cb_x) (Cσ_x := Cσ_x)
    (Cℓ_x := (Q : ℝ)) (Cg_x := (G : ℝ)) (Cb := |A| + |B|) hmrt
    (fun _ _ ↦ A) (fun _ _ ↦ C) (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x)
    continuous_const continuous_const
    (continuous_const.mul continuous_fst) (continuous_const.mul continuous_id)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun x u ↦ by
      rw [abs_mul, abs_of_nonneg Q.coe_nonneg]
      nlinarith [Q.coe_nonneg, abs_nonneg x, abs_nonneg u])
    (fun x ↦ by
      rw [abs_mul, abs_of_nonneg G.coe_nonneg]
      nlinarith [G.coe_nonneg, abs_nonneg x])
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    (fun x u ↦ by
      calc |A * x + B * u| ≤ |A * x| + |B * u| := abs_add_le _ _
        _ = |A| * |x| + |B| * |u| := by rw [abs_mul, abs_mul]
        _ ≤ (|A| + |B|) * (1 + |x| + |u|) := by
            nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg x, abs_nonneg u])
    sys

/-- **16.14 / 16.17 Linear-Quadratic stochastic adjoint optimality ([yongzhou1999]).** For the
unconstrained LQ stochastic optimal control problem (`Q, R, G ≥ 0`), if `(sys_opt, p, q, β, p₀)`
satisfies the adjoint BSDE and the first-order adjoint feedback condition
`B p_t + D q_t + R u*_t = 0` almost everywhere on `(0, T] × Ω`, then `sys_opt` minimizes the
expected quadratic cost over all `StrongControlledSystem`. This differs from [yongzhou1999] by
deducing LQ global optimality directly from the predictable `L²` adjoint duality identity. -/
@[main_result, cite yongzhou1999 "Chapter 6, Section 4, Adjoint LQ optimality characterization"
  (relation := adapted)]
theorem lq_stochastic_adjoint_optimality {T : ℝ≥0} (A B C D : ℝ) (Q R G : ℝ≥0) (x₀ : ℝ)
    (sys_opt : StrongControlledSystem
      (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
        fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ))
    {p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {q β : PredictableL2 wienerMeasure wienerFiltration T}
    {p₀ : C(ℝ≥0, ℝ) → ℝ}
    (hadj : IsStochasticAdjointSolution
      (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
        fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)
      (fun _ _ ↦ A) (fun _ _ ↦ C) (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x)
      sys_opt p q β p₀)
    (hp_pred : IsStronglyPredictable wienerFiltration p)
    (h_fb : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        B * p z.1 z.2 + D * q z + (R : ℝ) * sys_opt.control.process z.1 z.2) =ᵐ[
      MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration] 0)
    (sys : StrongControlledSystem
      (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
        fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)) :
    expectedHorizonCost wienerMeasure T
        (fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2))
        (fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2))
        sys_opt.state sys_opt.control.process ≤
      expectedHorizonCost wienerMeasure T
        (fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2))
        (fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2))
        sys.state sys.control.process := by
  refine sufficient_stochastic_maximum_principle
    (Cb := |A| + |B|) (Cℓ := (Q : ℝ) + (R : ℝ)) (Cg := (G : ℝ))
    (Cb_x := |A|) (Cσ_x := |C|) (Cℓ_x := (Q : ℝ))
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    (fun x u ↦ by
      calc |A * x + B * u| ≤ |A * x| + |B * u| := abs_add_le _ _
        _ = |A| * |x| + |B| * |u| := by rw [abs_mul, abs_mul]
        _ ≤ (|A| + |B|) * (1 + |x| + |u|) := by
            nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg x, abs_nonneg u])
    (continuous_const.mul
      ((continuous_const.mul (continuous_fst.pow 2)).add
        (continuous_const.mul (continuous_snd.pow 2))))
    (fun x u ↦ by
      dsimp only
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Q.coe_nonneg, R.coe_nonneg, sq_nonneg x, sq_nonneg u])
    (continuous_const.mul (continuous_const.mul (continuous_id.pow 2)))
    (fun x ↦ by
      dsimp only
      rw [abs_of_nonneg (by positivity)]
      nlinarith [G.coe_nonneg, sq_nonneg x])
    (fun _ _ ↦ A) (fun _ _ ↦ C) (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x)
    continuous_const continuous_const (continuous_const.mul continuous_fst)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun x u ↦ by
      rw [abs_mul, abs_of_nonneg Q.coe_nonneg]
      nlinarith [Q.coe_nonneg, abs_nonneg x, abs_nonneg u])
    sys_opt hadj hp_pred
    (fun x y ↦ by
      have hsq : 0 ≤ 1 / 2 * (G : ℝ) * (x - y) ^ 2 := by positivity
      linarith [show 1 / 2 * (G : ℝ) * x ^ 2 - 1 / 2 * (G : ℝ) * y ^ 2 -
        (G : ℝ) * y * (x - y) = 1 / 2 * (G : ℝ) * (x - y) ^ 2 by ring])
    ?_ sys
  filter_upwards [h_fb] with z hz x u _
  have hz' : B * p z.1 z.2 + D * q z + (R : ℝ) * sys_opt.control.process z.1 z.2 = 0 := hz
  dsimp only [stochasticPontryaginHamiltonian]
  have h_id : (A * x + B * u) * p z.1 z.2 + (C * x + D * u) * q z +
        1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2) -
      ((A * sys_opt.state z.1 z.2 + B * sys_opt.control.process z.1 z.2) * p z.1 z.2 +
        (C * sys_opt.state z.1 z.2 + D * sys_opt.control.process z.1 z.2) * q z +
        1 / 2 * ((Q : ℝ) * sys_opt.state z.1 z.2 ^ 2 +
          (R : ℝ) * sys_opt.control.process z.1 z.2 ^ 2)) -
      (A * p z.1 z.2 + C * q z + (Q : ℝ) * sys_opt.state z.1 z.2) *
        (x - sys_opt.state z.1 z.2) =
      (B * p z.1 z.2 + D * q z + (R : ℝ) * sys_opt.control.process z.1 z.2) *
        (u - sys_opt.control.process z.1 z.2) +
      1 / 2 * (Q : ℝ) * (x - sys_opt.state z.1 z.2) ^ 2 +
      1 / 2 * (R : ℝ) * (u - sys_opt.control.process z.1 z.2) ^ 2 := by ring
  rw [hz', zero_mul, zero_add] at h_id
  have hq : 0 ≤ 1 / 2 * (Q : ℝ) * (x - sys_opt.state z.1 z.2) ^ 2 := by positivity
  have hr : 0 ≤ 1 / 2 * (R : ℝ) * (u - sys_opt.control.process z.1 z.2) ^ 2 := by positivity
  linarith [h_id, hq, hr]

end OptimizationDynamics.OptimalControl.Stochastic

