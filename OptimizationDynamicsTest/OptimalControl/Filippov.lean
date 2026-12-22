/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.Filippov.Existence
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Invariance
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.NormNum

/-! # Actual Filippov trajectories, null modifications and inward discontinuities -/

noncomputable section

open Filter Function MeasureTheory Metric Set ODE
open scoped Topology

namespace OptimizationDynamicsTest.Filippov

private def spike (x : ℝ) : ℝ := if x = 0 then 100 else 1

private lemma spike_ae : spike =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
  simp [spike, hx]

private lemma spike_bound : ∀ᵐ x ∂volume, ‖spike x‖ ≤ (1 : NNReal) * (1 + ‖x‖) := by
  filter_upwards [spike_ae] with x hx
  simp [hx]

-- The original bound is genuinely only a.e.; a pointwise hypothesis with this C would fail.
example : ¬ ‖spike 0‖ ≤ (1 : ℝ) * (1 + ‖(0 : ℝ)‖) := by norm_num [spike]

private lemma spike_fiber (x : ℝ) : filippovSet volume spike x = {(1 : ℝ)} :=
  (filippovSet_congr_ae spike_ae x).trans (filippovSet_of_continuousAt continuousAt_const)

private lemma constant_field :
    IsLocallyCaratheodoryLipschitz (fun _ (_ : ℝ) ↦ (1 : ℝ)) (fun _ ↦ 0) := by
  refine ⟨locallyIntegrable_zero, .of_forall fun _ ↦ le_rfl,
    fun _ ↦ aestronglyMeasurable_const, locallyIntegrable_const _, .of_forall fun _ x y ↦ ?_⟩
  simp

private theorem actual_spike_formula {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    filippovSolution spike_bound s x t = x + (t - s) := by
  have hspec := filippovSolution_spec spike_bound s x
  have hd : ∀ᵐ r ∂volume.restrict (Icc s t),
      HasDerivAt (filippovSolution spike_bound s x) 1 r := by
    have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hspec.2.1.2]
      with r ⟨v, hv, hmem⟩
    rw [spike_fiber, mem_singleton_iff] at hmem
    simpa only [hmem] using hv
  have hc : ContDiff ℝ 1 (fun r : ℝ ↦ x + (r - s)) :=
    contDiff_const.add (contDiff_id.sub contDiff_const)
  have heq := (constant_field.on_Icc hst).eqOn_of_ae_hasDerivAt_of_eq
    (left_mem_Icc.mpr hst) (hspec.2.1.1 t hst)
    hc.contDiffOn.absolutelyContinuousOnInterval hd
    (.of_forall fun r ↦ by
      have hd := (hasDerivAt_const r x).add ((hasDerivAt_id r).sub_const s)
      apply hd.congr_deriv
      simp)
    (by simpa only [sub_self, add_zero] using hspec.1)
  exact heq (right_mem_Icc.mpr hst)

-- This is the actual path selected from the raw a.e. field bound, rather than a supplied path.
example {t : ℝ} (ht : 0 ≤ t) : filippovSolution spike_bound 0 0 t = t := by
  simpa using actual_spike_formula ht 0

private def inwardJump (x : ℝ) : ℝ := if x < 0 then 1 else -1

private lemma inward_bound :
    ∀ᵐ x ∂volume, ‖inwardJump x‖ ≤ (1 : NNReal) * (1 + ‖x‖) := by
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x < 0 <;> simp [inwardJump, hx]

private lemma inward_fiber_neg {x : ℝ} (hx : x < 0) :
    filippovSet volume inwardJump x = {(1 : ℝ)} := by
  have heq : inwardJump =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_eq_left hy
  exact (filippovSet_congr_nhds heq).trans (filippovSet_of_continuousAt continuousAt_const)

private lemma inward_fiber_pos {x : ℝ} (hx : 0 < x) :
    filippovSet volume inwardJump x = {(-1 : ℝ)} := by
  have heq : inwardJump =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_right (not_lt.mpr hy.le)
  exact (filippovSet_congr_nhds heq).trans (filippovSet_of_continuousAt continuousAt_const)

private lemma inward_fiber_zero : filippovSet volume inwardJump 0 = Icc (-1) 1 := by
  have hleft : (1 : ℝ) ∈ filippovSet volume inwardJump 0 := by
    apply mem_filippovSet_of_isOpen_closure_tendsto (S := Iio (0 : ℝ)) isOpen_Iio
      (by simp [closure_Iio])
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_left hy : inwardJump y = 1).symm
  have hright : (-1 : ℝ) ∈ filippovSet volume inwardJump 0 := by
    apply mem_filippovSet_of_isOpen_closure_tendsto (S := Ioi (0 : ℝ)) isOpen_Ioi
      (by simp [closure_Ioi])
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_right (not_lt.mpr hy.le) : inwardJump y = -1).symm
  apply Subset.antisymm
  · apply filippovSet_subset_of_isClosed_convex isClosed_Icc (convex_Icc _ _)
      (δ := 1) zero_lt_one (N := ∅) measure_empty
    intro y _
    by_cases hy : y < 0 <;> norm_num [inwardJump, hy]
  · rw [← segment_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact (convex_filippovSet volume inwardJump 0).segment_subset hright hleft

example : (0 : ℝ) ∈ filippovSet volume inwardJump 0 ∧ inwardJump 0 ≠ 0 := by
  rw [inward_fiber_zero]
  norm_num [inwardJump]

private lemma inward_radial (x v : ℝ) (hv : v ∈ filippovSet volume inwardJump x) : x * v ≤ 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [inward_fiber_neg hx, mem_singleton_iff] at hv
    rw [hv, mul_one]
    exact hx.le
  · simp
  · rw [inward_fiber_pos hx, mem_singleton_iff] at hv
    rw [hv, mul_neg_one]
    exact neg_nonpos.mpr hx.le

private theorem actual_inward_zero {t : ℝ} (ht : 0 ≤ t) :
    filippovSolution inward_bound 0 0 t = 0 := by
  have hspec := filippovSolution_spec inward_bound 0 0
  have hd : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) t),
      ∃ v, HasDerivAt (filippovSolution inward_bound 0 0) v r ∧
        (0 < ‖filippovSolution inward_bound 0 0 r‖ →
          inner ℝ (filippovSolution inward_bound 0 0 r) v ≤ 0) := by
    have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hr ↦ hr.1
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hspec.2.1.2]
      with r ⟨v, hv, hmem⟩
    refine ⟨v, hv, fun _ ↦ ?_⟩
    simpa only [Real.inner_apply] using inward_radial _ _ hmem
  exact norm_le_zero_iff.mp (norm_le_of_absolutelyContinuousOnInterval_ae_inner_nonpos ht
    (hspec.2.1.1 t ht) (le_refl 0) (by simp [hspec.1]) hd t (right_mem_Icc.mpr ht))

-- Sliding can remain on a null discontinuity surface for the entire time interval.
example {t : ℝ} (ht : 0 ≤ t) : filippovSolution inward_bound 0 0 t = 0 := actual_inward_zero ht

-- The same actual curve does not solve the original pointwise vector field a.e. in time.
example : ¬ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
    HasDerivAt (filippovSolution inward_bound 0 0)
      (inwardJump (filippovSolution inward_bound 0 0 t)) t := by
  intro hbad
  have hf : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), False := by
    filter_upwards [hbad, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff])] with t ht htI ht0
    have htpos : 0 < t := lt_of_le_of_ne htI.1 (Ne.symm ht0)
    have heq : filippovSolution inward_bound 0 0 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds htpos] with r hr
      exact actual_inward_zero hr.le
    have hz := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    have hcontra := ht.unique hz
    norm_num [actual_inward_zero htI.1, inwardJump] at hcontra
  have hz := (ae_iff.mp hf)
  norm_num [Measure.restrict_apply_univ] at hz

-- Positivity on open sets is necessary for nonemptiness, even for the zero field.
example (f : ℝ → ℝ) (x : ℝ) : filippovSet (0 : Measure ℝ) f x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hh := mem_filippovSet_iff.mp hv 1 zero_lt_one univ (by simp)
  simp at hh

end OptimizationDynamicsTest.Filippov
