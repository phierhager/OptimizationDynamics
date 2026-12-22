/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.HilbertRademacher
import OptimizationDynamics.Dynamics.ProjectedFlow
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Global
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Infinite-dimensional velocities and actual projected exponential evolution -/

noncomputable section

open Filter Function MeasureTheory Metric Set OptimizationDynamics ODE
open scoped Topology InnerProductSpace

namespace OptimizationDynamicsTest.HilbertRademacher

private abbrev H := lp (fun _ : ℕ ↦ ℝ) 2
private def e : H := lp.single 2 0 (1 : ℝ)

private lemma norm_e : ‖e‖ = 1 := by
  simpa only [e, norm_one] using lp.norm_single (E := fun _ : ℕ ↦ ℝ)
    (p := 2) (by norm_num : (0 : ENNReal) < 2) (0 : ℕ) (1 : ℝ)

private def corner (t : ℝ) : H := |t| • e

private lemma corner_lipschitz : LipschitzWith 1 corner := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [corner, dist_eq_norm, ← sub_smul, norm_smul, norm_e, mul_one, NNReal.coe_one,
    one_mul, Real.norm_eq_abs]
  exact abs_abs_sub_abs_le_abs_sub s t

-- The ambient Hilbert space is infinite dimensional; no finite-dimensional instance is supplied.
example : ∀ᵐ t : ℝ, HasDerivAt corner (deriv corner t) t :=
  corner_lipschitz.hilbert_rademacher

-- The weak-compactness construction supplies an actual velocity across both sides of the corner.
example : ∃ v : ℝ → H, IntervalIntegrable v volume (-1) 1 ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, corner t = corner (-1) + ∫ s in (-1)..t, v s) ∧
      (∫ s in (-1 : ℝ)..1, v s) = 0 := by
  obtain ⟨v, hv, hrep⟩ := corner_lipschitz.exists_integral_velocity_hilbert
    (a := -1) (b := 1) (by norm_num)
  refine ⟨v, hv, hrep, ?_⟩
  have hh := hrep 1 (by norm_num)
  have heq : e + (∫ s in (-1 : ℝ)..1, v s) = e + 0 := by
    simpa [corner] using hh.symm
  exact add_left_cancel heq

-- The a.e. assertion cannot be strengthened to differentiability at every time.
example : ¬ DifferentiableAt ℝ corner 0 := by
  intro hd
  have heval := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).differentiableAt.comp 0 hd
  change DifferentiableAt ℝ (fun t ↦ corner t 0) 0 at heval
  have heq : (fun t ↦ corner t 0) = abs := by
    funext t
    simp [corner, e]
  rw [heq] at heval
  exact not_differentiableAt_abs_zero heval

private lemma identity_monotone : (SetValuedOperator.ofFunction (id : H → H)).IsMonotone := by
  intro x y u v hu hv
  change u = x at hu
  change v = y at hv
  subst u
  subst v
  exact real_inner_self_nonneg

private def actual (t : ℝ) (p : H) : H :=
  projectedEvolution (C := univ) univ_nonempty isClosed_univ convex_univ
    identity_monotone continuous_id t p

private lemma negIdentity_regular :
    IsLocallyCaratheodoryLipschitz (fun _ (x : H) ↦ -x) (fun _ ↦ 1) := by
  refine ⟨locallyIntegrable_const 1, .of_forall fun _ ↦ zero_le_one,
    fun _ ↦ aestronglyMeasurable_const, ?_, .of_forall fun _ x y ↦ ?_⟩
  · simpa only [neg_zero] using (locallyIntegrable_zero :
      LocallyIntegrable (fun _ : ℝ ↦ (0 : H)) volume)
  · change ‖-x - (-y)‖ ≤ (1 : ℝ) * ‖x - y‖
    rw [neg_sub_neg, norm_sub_rev y x, one_mul]

private def exponential (p : H) (t : ℝ) : H := Real.exp (-t) • p

private lemma exponential_ac (p : H) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (exponential p) a b := by
  have hc : ContDiff ℝ 1 (exponential p) :=
    (Real.contDiff_exp.comp contDiff_id.neg).smul contDiff_const
  exact hc.contDiffOn.absolutelyContinuousOnInterval

private lemma exponential_deriv (p : H) (t : ℝ) :
    HasDerivAt (exponential p) (-exponential p t) t := by
  have hd := (((hasDerivAt_id t).neg).exp).smul_const p
  apply hd.congr_deriv
  simp [exponential, neg_smul]

-- The actual infinite-dimensional projected trajectory is identified, not supplied as a hypothesis.
example (p : H) {t : ℝ} (ht : 0 ≤ t) : actual t p = Real.exp (-t) • p := by
  have hspec := projectedEvolution_hilbert_spec (C := (univ : Set H)) univ_nonempty
    isClosed_univ convex_univ identity_monotone continuous_id (mem_univ p)
  have hT (x : H) : posTangentConeAt (univ : Set H) x = univ :=
    tangentConeAt_of_mem_nhds Filter.univ_mem
  have hP := isMetricProjection_metricProjection (s := (univ : Set H)) univ_nonempty
    isClosed_univ.isComplete convex_univ
  have hder : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) t),
      HasDerivAt (fun s ↦ actual s p) (-actual r p) r := by
    have hraw := (ae_restrict_iff' measurableSet_Ioi).mp hspec.2.1.2.2
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hraw, show ∀ᵐ r : ℝ, r ≠ 0 by simp [ae_iff]] with r hr hr0 hrI
    have hrpos : 0 < r := hrI.1.lt_of_ne' hr0
    have hd := hr hrpos
    change HasDerivAt (fun s ↦ actual s p)
      (metricProjection (posTangentConeAt univ (actual r p)) (-actual r p)) r at hd
    rw [hT, hP.apply_of_mem (mem_univ _)] at hd
    exact hd
  have heq := (negIdentity_regular.on_Icc ht).eqOn_of_ae_hasDerivAt_of_eq
    (left_mem_Icc.mpr ht) (hspec.2.1.2.1 t ht) (exponential_ac p 0 t) hder
    (.of_forall (exponential_deriv p)) (by simpa [exponential] using hspec.1)
  exact heq (right_mem_Icc.mpr ht)

end OptimizationDynamicsTest.HilbertRademacher
