/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
import Mathlib.Tactic.NormNum

/-! # Measurable-time ODE factories and the domain of uniqueness -/

noncomputable section

open Filter MeasureTheory Set ODE
open scoped Topology

namespace OptimizationDynamicsTest.Caratheodory

private lemma forcing_hyp {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) :
    IsCaratheodoryLipschitzOn (fun t _ ↦ g t) a b (fun _ ↦ 0) := by
  refine ⟨hab, integrableOn_zero, .of_forall fun _ ↦ le_refl _,
    fun _ ↦ hg.aestronglyMeasurable, hg, .of_forall fun _ _ _ ↦ ?_⟩
  simp

-- No finite-dimensional or separable-space hypothesis, and no bound on the time forcing.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : IntegrableOn g (Icc a b))
    (x₀ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    (forcing_hyp hab hg).forwardSol x₀ t = x₀ + ∫ s in a..t, g s :=
  (forcing_hyp hab hg).forwardSol_eq_add_intervalIntegral x₀ t ht

private def switch (t : ℝ) : ℝ := {s : ℝ | s ≤ 1}.indicator (fun _ ↦ 1) t

private lemma switch_integrable : IntegrableOn switch (Icc 0 2) :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Iic

-- An actual discontinuous time forcing produces nonzero motion from zero initial data.
example : (forcing_hyp (by norm_num : (0 : ℝ) ≤ 2) switch_integrable).forwardSol 0 2 = 1 := by
  let hf := forcing_hyp (by norm_num : (0 : ℝ) ≤ 2) switch_integrable
  rw [hf.forwardSol_eq_add_intervalIntegral 0 2 (by norm_num)]
  change 0 + (∫ s in (0 : ℝ)..2, {r : ℝ | r ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) s) = 1
  rw [intervalIntegral.integral_indicator (by norm_num : (1 : ℝ) ∈ Icc 0 2)]
  norm_num

-- A discontinuous coefficient multiplying the state also constructs a genuine AC solution.
example (x₀ : ℝ) :
    AbsolutelyContinuousOnInterval (isCaratheodoryLipschitzOn_indicator_mul.forwardSol x₀) 0 2 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
        HasDerivAt (isCaratheodoryLipschitzOn_indicator_mul.forwardSol x₀)
          ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t *
            isCaratheodoryLipschitzOn_indicator_mul.forwardSol x₀ t) t :=
  ⟨isCaratheodoryLipschitzOn_indicator_mul.absolutelyContinuousOnInterval_forwardSol x₀,
    isCaratheodoryLipschitzOn_indicator_mul.ae_hasDerivAt_forwardSol x₀⟩

-- Genuine uniqueness uses the actual interval domain, with the standard continuous-map type.
example (x₀ : ℝ) : ∃! u : C(Icc (0 : ℝ) 2, ℝ), ∀ t : Icc (0 : ℝ) 2,
    u t = x₀ + ∫ s in 0..(t : ℝ),
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) s *
        IccExtend (by norm_num) u s :=
  isCaratheodoryLipschitzOn_indicator_mul.existsUnique_forward_solution x₀

example (x₀ : ℝ) :
    isCaratheodoryLipschitzOn_indicator_mul.backwardSol
      (isCaratheodoryLipschitzOn_indicator_mul.forwardSol x₀ 2) 0 = x₀ :=
  isCaratheodoryLipschitzOn_indicator_mul.backwardSol_forwardSol x₀

-- The global-in-state Lipschitz condition is substantive; local Lipschitz x² does not suffice.
example (k : ℝ → ℝ) :
    ¬ IsCaratheodoryLipschitzOn (fun _ (x : ℝ) ↦ x ^ 2) 0 1 k :=
  not_isCaratheodoryLipschitzOn_sq k

private def patched (t : ℝ) : ℝ := if t < 0 then 1 else 0

private lemma patched_continuous : ContinuousOn patched (Icc 0 2) := by
  apply (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 2)).congr
  intro t ht
  simp [patched, not_lt_of_ge ht.1]

-- Valid real-line extensions need only agree on the interval. They may differ elsewhere.
example : EqOn patched
    ((forcing_hyp (by norm_num : (0 : ℝ) ≤ 2) (integrableOn_zero (ε' := ℝ))).forwardSol 0)
      (Icc 0 2) := by
  let hf := forcing_hyp (by norm_num : (0 : ℝ) ≤ 2) (integrableOn_zero (ε' := ℝ))
  apply hf.eqOn_forwardSol_of_eq_add_intervalIntegral patched_continuous
  intro t ht
  simp [patched, not_lt_of_ge ht.1]

example : patched ≠ (fun _ : ℝ ↦ 0) := by
  intro h
  have hh := congrFun h (-1)
  norm_num [patched] at hh

-- The degenerate interval is included and still has the prescribed initial value.
example (x₀ : ℝ) :
    (forcing_hyp (a := 0) (b := 0) le_rfl (integrableOn_zero (ε' := ℝ))).forwardSol x₀ 0 = x₀ :=
  (forcing_hyp (a := 0) (b := 0) le_rfl (integrableOn_zero (ε' := ℝ))).forwardSol_initial x₀

end OptimizationDynamicsTest.Caratheodory
