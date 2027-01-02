/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
public import OptimizationDynamics.OptimalControl.Stochastic.WienerMRT
public import OptimizationDynamics.OptimalControl.Stochastic.BSDE
public import OptimizationDynamics.Probability.WienerMRTCore
import OptimizationDynamics.Probability.WienerEulerIntegrals
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous

/-! # Tests for Reflected Wiener BSDEs and Penalized BSDE Approximation

Verifies:
1. A nontrivial **binding-obstacle** reflected Wiener BSDE with `f(t, ω, y, z) = -1`, `ξ = 1`,
   `S(t, ω) = 1`, solved explicitly by `Y = 1`, `Z = 0`, `β = -1`, `Y₀ = 1`, `K(t, ω) = t`
   (strictly increasing push process because the obstacle binds everywhere on `[0, T]`).
2. Unconditional penalized BSDE existence via `existsUnique_penalized_wiener_bsde` with zero
   `HasMartingaleRepresentation` hypothesis.
3. Exact hitting-time identity `reflected_bsde_hitting_time_exact` on the binding-obstacle test.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open scoped NNReal

namespace OptimizationDynamicsTest.OptimalControl.ReflectedBSDE

/-- Constant `-1` in `PredictableL2 wienerMeasure wienerFiltration T`. -/
def negOnePred (T : ℝ≥0) : PredictableL2 wienerMeasure wienerFiltration T :=
  -wienerOnePred T

/-- Binding-obstacle reflected BSDE example:
`f = -1`, `ξ = 1`, `S = 1`, `Y = 1`, `Z = 0`, `β = -1`, `Y₀ = 1`, `K(t) = t`. -/
theorem binding_obstacle_isReflectedSolution (T : ℝ≥0) :
    IsReflectedWienerBSDESolution T
      (fun _ _ _ _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ))
      (fun _ _ ↦ (1 : ℝ)) 0 (negOnePred T) (fun _ ↦ (1 : ℝ)) (fun t _ ↦ (t : ℝ)) where
  init_meas := stronglyMeasurable_const
  init_memLp := memLp_const 1
  push_zero := ae_of_all _ fun _ ↦ rfl
  push_mono := ae_of_all _ fun _ _ _ _ _ hst ↦ NNReal.coe_le_coe.mpr hst
  push_cont := ae_of_all _ fun _ ↦ NNReal.continuous_coe.continuousOn
  push_adapted _ _ := stronglyMeasurable_const
  push_memLp := memLp_const (T : ℝ)
  process_eq := by
    have hD_neg : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        wienerDriftProcess T (negOnePred T) t ω = -(t : ℝ) := by
      have hneg_ae : (⇑(negOnePred T) : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) =ᵐ[
          (timeMeasureT T).prod wienerMeasure] fun _ ↦ (-1 : ℝ) := by
        have h1 := ae_of_ae_trim wienerFiltration.predictable_le_prod
          (Lp.coeFn_neg (wienerOnePred T))
        have h2 := ae_of_ae_trim wienerFiltration.predictable_le_prod (wienerOnePred_ae T)
        filter_upwards [h1, h2] with p hn ho
        change (-wienerOnePred T) p = (-1 : ℝ)
        rw [hn, Pi.neg_apply, ho]
      have hslice := Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hneg_ae)
      filter_upwards [MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval (negOnePred T), hslice] with ω hall hω
      intro t ht
      have hall' : wienerDriftProcess T (negOnePred T) t ω =
          ∫ s in Set.Ioc 0 t, (negOnePred T) (s, ω) ∂brownianTimeMeasure := hall t ht
      rw [hall']
      have hI : ∀ᵐ r ∂(brownianTimeMeasure.restrict (Set.Ioc 0 t)),
          (negOnePred T) (r, ω) = (-1 : ℝ) := by
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T ht]
        exact (hω.mono fun r hr ↦ by dsimp only [Prod.swap] at hr; exact hr).filter_mono
          ae_restrict_le
      rw [integral_congr_ae hI]
      have hbt_Ioc : brownianTimeMeasure (Set.Ioc (0 : ℝ≥0) t) = ENNReal.ofReal (t : ℝ) := by
        rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
          MathFin.ItoIntegralL2.timeMeasure_Ioc]; simp
      simp [Measure.real, hbt_Ioc]
    have hI0 : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, wienerItoIntegralProcess T 0 t ω = 0 := by
      have hq : ∀ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, ∀ᵐ ω ∂wienerMeasure,
          wienerItoIntegralProcess T 0 q.1 ω = 0 := fun q ↦ by
        have hm := wienerItoIntegralProcess_modification T 0 q.2
        rw [map_zero] at hm
        exact hm.trans (Lp.coeFn_zero ℝ 2 wienerMeasure)
      have hT : ∀ᵐ ω ∂wienerMeasure, wienerItoIntegralProcess T 0 T ω = 0 := by
        have hm := wienerItoIntegralProcess_modification T 0 le_rfl
        rw [map_zero] at hm
        exact hm.trans (Lp.coeFn_zero ℝ 2 wienerMeasure)
      have : Countable {q : ℚ≥0 // (q : ℝ≥0) ≤ T} :=
        Function.Injective.countable (f := fun q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T} ↦ (q.1 : ℚ))
          fun _ _ h ↦ Subtype.ext (NNRat.cast_injective h)
      filter_upwards [ae_all_iff.mpr hq, hT, wienerItoIntegralProcess_continuousOn T 0]
        with ω hωq hωT hcont
      intro t htT
      rcases eq_or_lt_of_le htT with rfl | hltT
      · exact hωT
      · have hseq : ∃ seq : ℕ → {q : ℚ≥0 // (q : ℝ≥0) ≤ T},
            Tendsto (fun n ↦ ((seq n).1 : ℝ≥0)) atTop (nhds t) := by
          have hq' : ∀ n : ℕ, ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧
              (q : ℝ≥0) < min T (t + (1 / ((n : ℝ≥0) + 1))) := fun n ↦ by
            have hlt' : (t : ℝ) < (min T (t + (1 / ((n : ℝ≥0) + 1))) : ℝ≥0) := by
              simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
                NNReal.coe_natCast, lt_min_iff]
              exact ⟨hltT, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
            exact ⟨⟨q, by exact_mod_cast (t.coe_nonneg.trans hq1.le)⟩,
              by exact_mod_cast hq1, by exact_mod_cast hq2⟩
          choose q hq1 hq2 using hq'
          refine ⟨fun n ↦ ⟨q n, (hq2 n).le.trans (min_le_left _ _)⟩, ?_⟩
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            (fun n ↦ (hq1 n).le) (fun n ↦ (hq2 n).le.trans (min_le_right _ _))
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have := (tendsto_const_nhds (x := (t : ℝ))).add h0
          rw [add_zero] at this
          exact NNReal.tendsto_coe.mp this
        obtain ⟨seq, hseq⟩ := hseq
        have hl := (hcont.continuousWithinAt ⟨zero_le, htT⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Eventually.of_forall fun n ↦ ⟨zero_le, (seq n).2⟩))
        have hr : Tendsto (fun n ↦ wienerItoIntegralProcess T 0 (seq n).1 ω) atTop (nhds 0) :=
          tendsto_const_nhds.congr fun n ↦ (hωq (seq n)).symm
        exact tendsto_nhds_unique hl hr
    filter_upwards [hD_neg, hI0] with ω hD hI
    intro t ht
    rw [hD t ht, hI t ht]; ring
  driver_ae := by
    filter_upwards [Lp.coeFn_neg (wienerOnePred T), wienerOnePred_ae T] with p hneg h1
    change (-wienerOnePred T) p = (-1 : ℝ)
    rw [hneg, Pi.neg_apply, h1]
  terminal_ae := ae_of_all _ fun _ ↦ rfl
  obstacle_le := ae_of_all _ fun _ _ _ ↦ le_rfl
  skorokhod_flat := ae_of_all _ fun _ s t hst _ hlt ↦
    absurd (hlt s ⟨le_rfl, hst⟩) (lt_irrefl 1)

/-- Concrete unconditional penalized BSDE existence test for `f = 0`, `ξ = 0`, `S = 1`. -/
theorem penalized_const_obstacle_exists (T : ℝ≥0) (n : ℕ) :
    ∃ Y Z β Y₀,
      IsWienerBSDESolution T (penalizedDriver (fun _ _ _ _ ↦ 0) (fun _ _ ↦ 1) n)
        (fun _ ↦ 0) Y Z β Y₀ ∧ IsStronglyPredictable wienerFiltration Y := by
  have hS_sp : IsStronglyPredictable wienerFiltration (fun _ _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const
  exact (existsUnique_penalized_wiener_bsde (T := T) (Ly := 0) (Lz := 0) n
    (f := fun _ _ _ _ ↦ (0 : ℝ)) (ξ := fun _ ↦ (0 : ℝ)) (S := fun _ _ ↦ (1 : ℝ))
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ _ _ _ ↦ by simp)
    (memLp_const (0 : ℝ))
    hS_sp
    (memLp_const (max (1 : ℝ) 0))
    stronglyMeasurable_const
    (memLp_const (0 : ℝ))).1

/-- Concrete hitting-time identity check on the binding obstacle: `τ* = 0` and `K(τ*) = 0`. -/
theorem binding_obstacle_hitting_time (T : ℝ≥0) :
    let τStar : C(ℝ≥0, ℝ) → ℝ≥0 := fun _ ↦
      sInf ({t : ℝ≥0 | t ∈ Set.Icc 0 T ∧ (1 : ℝ) = 1} ∪ {T})
    ∀ᵐ ω ∂wienerMeasure, τStar ω ≤ T ∧ (τStar ω : ℝ) = 0 := by
  have h := reflected_bsde_hitting_time_exact (binding_obstacle_isReflectedSolution T)
    (ae_of_all _ fun _ ↦ continuousOn_const)
  filter_upwards [h] with ω hω
  exact ⟨hω.1, hω.2.1⟩

end OptimizationDynamicsTest.OptimalControl.ReflectedBSDE
