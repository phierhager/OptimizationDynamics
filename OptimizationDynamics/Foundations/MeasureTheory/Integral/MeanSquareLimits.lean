/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Actual first and second moment limits under mean-square convergence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-- Mean-square convergence of actual L2 functions gives convergence of their
actual second moments on an arbitrary measure space. -/
theorem integral_sq_tendsto_of_mean_square {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : ∀ n, MemLp (Y n) 2 μ)
    (hconv : Tendsto (fun n ↦ ∫ ω, (Y n ω - X ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, Y n ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, X ω ^ 2 ∂μ)) := by
  let x : Lp ℝ 2 μ := hX.toLp X
  let y (n : ℕ) : Lp ℝ 2 μ := (hY n).toLp (Y n)
  have hx : (x : Ω → ℝ) =ᵐ[μ] X := hX.coeFn_toLp
  have hy (n : ℕ) : (y n : Ω → ℝ) =ᵐ[μ] Y n := (hY n).coeFn_toLp
  have hdist (n : ℕ) : (∫ ω, (Y n ω - X ω) ^ 2 ∂μ) = ‖y n - x‖ ^ 2 := by
    rw [MathFin.lp_two_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (y n) x, hx, hy n] with ω hd hxω hyω
    rw [hd]
    simp only [Pi.sub_apply, hxω, hyω]
  have hsq : Tendsto (fun n ↦ ‖y n - x‖ ^ 2) atTop (𝓝 0) :=
    hconv.congr' (Eventually.of_forall hdist)
  have hn : Tendsto (fun n ↦ ‖y n - x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have ht : Tendsto y atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.mpr hn
  have hm := ((continuous_norm.tendsto x).comp ht).pow 2
  have hEy (n : ℕ) : (∫ ω, Y n ω ^ 2 ∂μ) = ‖y n‖ ^ 2 := by
    rw [MathFin.lp_two_norm_sq]
    exact integral_congr_ae ((hy n).mono fun _ h ↦ congrArg (fun a : ℝ ↦ a ^ 2) h.symm)
  have hEx : (∫ ω, X ω ^ 2 ∂μ) = ‖x‖ ^ 2 := by
    rw [MathFin.lp_two_norm_sq]
    exact integral_congr_ae (hx.mono fun _ h ↦ congrArg (fun a : ℝ ↦ a ^ 2) h.symm)
  rw [hEx]
  exact hm.congr' (Eventually.of_forall (fun n ↦ (hEy n).symm))

/-- Mean-square convergence of actual L2 random variables gives convergence
of their original expectations on a probability space. -/
theorem integral_tendsto_of_mean_square {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : ∀ n, MemLp (Y n) 2 μ)
    (hconv : Tendsto (fun n ↦ ∫ ω, (Y n ω - X ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, Y n ω ∂μ) atTop (𝓝 (∫ ω, X ω ∂μ)) := by
  have hroot : Tendsto (fun n ↦ Real.sqrt (∫ ω, (Y n ω - X ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hroot
  intro n
  rw [← integral_sub ((hY n).integrable (by norm_num)) (hX.integrable (by norm_num)),
    Real.norm_eq_abs]
  simpa only [Pi.sub_apply] using abs_integral_le_integral_abs.trans
    (MathFin.integral_abs_le_sqrt_integral_sq ((hY n).sub hX))

end MeasureTheory
