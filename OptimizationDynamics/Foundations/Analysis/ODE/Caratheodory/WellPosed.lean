/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Meta.Provenance

/-! # Well-posedness of actual Carathéodory solutions on their time interval

Uniqueness for real-line extensions is `EqOn`. On the standard space of continuous maps
from the closed time interval, it is ordinary uniqueness. No values outside the interval
are constrained. Initial-state estimates apply to the paths constructed from field data.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE.IsCaratheodoryLipschitzOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}

/-- An absolutely continuous curve with the original a.e. differential equation and initial
value equals the constructed path throughout the interval. -/
theorem eqOn_forwardSol_of_ae_hasDerivAt (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    {x : ℝ → E} {x₀ : E} (hx : AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t) (ha : x a = x₀) :
    EqOn x (hf.forwardSol x₀) (Icc a b) := by
  have hc : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hf.le] using hx.continuousOn
  apply hf.eqOn_forwardSol_of_eq_add_intervalIntegral hc
  intro t ht
  simpa only [ha] using
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hf.le
      (hf.integrableOn_comp hc)).mp ⟨hx, hd⟩ t ht

/-- The terminal-value counterpart of differential-equation uniqueness, restricted to the
closed time interval. -/
theorem eqOn_backwardSol_of_ae_hasDerivAt (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    {x : ℝ → E} {x₁ : E} (hx : AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t) (hb : x b = x₁) :
    EqOn x (hf.backwardSol x₁) (Icc a b) := by
  have hc : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hf.le] using hx.continuousOn
  apply hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hc
  intro t ht
  simpa only [hb] using
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      hf.le (hf.integrableOn_comp hc)).mp ⟨hx, hd⟩ t ht

/-- **Genuine interval uniqueness.** The original field conditions construct exactly one
continuous map on the standard closed-interval domain solving the integral equation.
This differs from real-line extension uniqueness in [paperlib2026ac] by stating ordinary
unique existence on the actual domain, rather than uniqueness of unconstrained extensions. -/
@[main_result, cite paperlib2026ac "ForwardSol and ForwardPerturbation" (relation := adapted)]
theorem existsUnique_forward_solution (hf : ODE.IsCaratheodoryLipschitzOn f a b k) (x₀ : E) :
    ∃! u : C(Icc a b, E), ∀ t : Icc a b,
      u t = x₀ + ∫ s in a..(t : ℝ), f s (IccExtend hf.le u s) := by
  let u : C(Icc a b, E) := ⟨fun t ↦ hf.forwardSol x₀ t,
    (hf.continuousOn_forwardSol x₀).comp_continuous continuous_subtype_val Subtype.prop⟩
  have hu : EqOn (IccExtend hf.le u) (hf.forwardSol x₀) (Icc a b) := by
    intro t ht
    rw [IccExtend_of_mem hf.le u ht]
    rfl
  refine ⟨u, ?_, ?_⟩
  · intro t
    change hf.forwardSol x₀ t = _
    rw [hf.forwardSol_eq_add_intervalIntegral x₀ t t.2]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hst : s ∈ Icc a b :=
      (Icc_subset_Icc_right t.2.2) (uIcc_of_le t.2.1 ▸ hs)
    change f s (hf.forwardSol x₀ s) = f s (IccExtend hf.le u s)
    rw [hu hst]
  · intro v hv
    have heq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral
      v.continuous.Icc_extend'.continuousOn (x₀ := x₀) (fun t ht ↦ by
        rw [IccExtend_of_mem hf.le v ht]
        exact hv ⟨t, ht⟩)
    ext t
    change v t = hf.forwardSol x₀ t
    simpa only [IccExtend_of_mem hf.le v t.2] using heq t.2

/-- Actual forward solutions satisfy the spatial exponential bound with the integrated
time-dependent coefficient. This differs from the supplied-curve perturbation estimate in
[paperlib2026ac] by applying it to the trajectories constructed from the field alone. -/
@[main_result, cite paperlib2026ac "norm_sub_le_of_eq_add_intervalIntegral" (relation := adapted)]
theorem forwardSol_norm_sub_le (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    (x₀ y₀ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖hf.forwardSol x₀ t - hf.forwardSol y₀ t‖ ≤
      ‖x₀ - y₀‖ * Real.exp (∫ s in a..t, k s) := by
  simpa only [forwardSol_initial, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero] using
    ODE.norm_sub_le_of_eq_add_intervalIntegral hf (hf.continuousOn_forwardSol x₀)
      (hf.continuousOn_forwardSol y₀) (hf.integrableOn_comp (hf.continuousOn_forwardSol y₀))
      (fun r hr ↦ by
        rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₀ r hr)
      (fun r hr ↦ by
        rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral y₀ r hr)
      t ht

/-- Actual backward solutions satisfy the corresponding spatial estimate from terminal data. -/
theorem backwardSol_norm_sub_le (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    (x₁ y₁ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖hf.backwardSol x₁ t - hf.backwardSol y₁ t‖ ≤
      ‖x₁ - y₁‖ * Real.exp (∫ s in t..b, k s) := by
  simpa only [backwardSol_terminal, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero] using
    ODE.norm_sub_le_of_eq_sub_intervalIntegral hf (hf.continuousOn_backwardSol x₁)
      (hf.continuousOn_backwardSol y₁) (hf.integrableOn_comp (hf.continuousOn_backwardSol y₁))
      (fun r hr ↦ by
        rw [hf.backwardSol_terminal]; exact hf.backwardSol_eq_sub_intervalIntegral x₁ r hr)
      (fun r hr ↦ by
        rw [hf.backwardSol_terminal]; exact hf.backwardSol_eq_sub_intervalIntegral y₁ r hr)
      t ht

/-- Evolving forward to the terminal time and then backward recovers the initial point. -/
theorem backwardSol_forwardSol (hf : ODE.IsCaratheodoryLipschitzOn f a b k) (x₀ : E) :
    hf.backwardSol (hf.forwardSol x₀ b) a = x₀ := by
  have heq := hf.eqOn_backwardSol_of_ae_hasDerivAt
    (hf.absolutelyContinuousOnInterval_forwardSol x₀) (hf.ae_hasDerivAt_forwardSol x₀) rfl
  simpa only [forwardSol_initial] using (heq (left_mem_Icc.mpr hf.le)).symm

/-- Evolving backward to the initial time and then forward recovers the terminal point. -/
theorem forwardSol_backwardSol (hf : ODE.IsCaratheodoryLipschitzOn f a b k) (x₁ : E) :
    hf.forwardSol (hf.backwardSol x₁ a) b = x₁ := by
  have heq := hf.eqOn_forwardSol_of_ae_hasDerivAt
    (hf.absolutelyContinuousOnInterval_backwardSol x₁) (hf.ae_hasDerivAt_backwardSol x₁) rfl
  simpa only [backwardSol_terminal] using (heq (right_mem_Icc.mpr hf.le)).symm

end ODE.IsCaratheodoryLipschitzOn
