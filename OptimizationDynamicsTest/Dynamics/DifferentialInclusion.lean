/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Invariance
import OptimizationDynamics.Foundations.Topology.SetValued
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Actual Marchaud paths, unbounded fields and a genuinely multivalued sliding fiber -/

noncomputable section

open Filter MeasureTheory Metric Set ODE
open OptimizationDynamics.Correspondence
open scoped Topology

namespace OptimizationDynamicsTest.DifferentialInclusion

private theorem identity_marchaud : IsMarchaudMap (fun x : ℝ ↦ {x}) := by
  apply isMarchaudMap_of_isClosed_graph (C := 1) (fun x ↦ singleton_nonempty x)
    (fun x ↦ convex_singleton x)
  · change IsClosed {p : ℝ × ℝ | p.2 = p.1}
    exact isClosed_eq continuous_snd continuous_fst
  · intro x v hv
    rw [mem_singleton_iff] at hv
    subst v
    simp

private theorem identity_field :
    IsLocallyCaratheodoryLipschitz (fun _ (x : ℝ) ↦ x) (fun _ ↦ 1) := by
  refine ⟨locallyIntegrable_const 1, .of_forall fun _ ↦ zero_le_one,
    fun _ ↦ aestronglyMeasurable_const, locallyIntegrable_zero, .of_forall fun _ x y ↦ ?_⟩
  simp

private def growth (s x t : ℝ) := Real.exp (t - s) * x

private lemma growth_ac (s x a b : ℝ) : AbsolutelyContinuousOnInterval (growth s x) a b := by
  have hc : ContDiff ℝ 1 (growth s x) :=
    (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).mul contDiff_const
  exact hc.contDiffOn.absolutelyContinuousOnInterval

private lemma growth_deriv (s x t : ℝ) : HasDerivAt (growth s x) (growth s x t) t := by
  have hd := (((hasDerivAt_id t).sub_const s).exp).mul_const x
  apply hd.congr_deriv
  simp [growth]

private theorem actual_growth_formula {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    identity_marchaud.solution s x t = Real.exp (t - s) * x := by
  have hspec := identity_marchaud.solution_spec s x
  have hd : ∀ᵐ r ∂volume.restrict (Icc s t),
      HasDerivAt (identity_marchaud.solution s x) (identity_marchaud.solution s x r) r := by
    have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hspec.2.2.2.2]
      with r ⟨v, hv, hmem⟩
    rw [mem_singleton_iff] at hmem
    simpa only [hmem] using hv
  have heq := (identity_field.on_Icc hst).eqOn_of_ae_hasDerivAt_of_eq
    (left_mem_Icc.mpr hst) (hspec.2.1 t hst) (growth_ac s x s t) hd
    (.of_forall (growth_deriv s x))
    (by simpa only [growth, sub_self, Real.exp_zero, one_mul] using hspec.1)
  exact heq (right_mem_Icc.mpr hst)

-- The actual selected path for an unbounded field is the nonconstant exponential trajectory.
example {t : ℝ} (ht : 0 ≤ t) : identity_marchaud.solution 0 1 t = Real.exp t := by
  simpa only [sub_zero, mul_one] using actual_growth_formula ht 1

example : ¬ ∃ M : ℝ, ∀ x v : ℝ, v ∈ ({x} : Set ℝ) → ‖v‖ ≤ M := by
  rintro ⟨M, hM⟩
  have hh := hM (|M| + 1) (|M| + 1) (mem_singleton _)
  rw [Real.norm_of_nonneg (by positivity)] at hh
  linarith [le_abs_self M]

example : ∀ R : ℝ, ∃ t ≥ (0 : ℝ), R < ‖identity_marchaud.solution 0 1 t‖ := by
  intro R
  let t := max R 0 + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨t, ht, ?_⟩
  rw [actual_growth_formula ht, sub_zero, mul_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he := Real.add_one_le_exp t
  dsimp [t] at he
  linarith [le_max_left R 0]

private def inward (x : ℝ) : Set ℝ := {v | |v| ≤ 1 ∧ x * v = -|x|}

private lemma inward_nonempty (x : ℝ) : (inward x).Nonempty := by
  rcases le_or_gt x 0 with hx | hx
  · exact ⟨1, by norm_num, by simp [abs_of_nonpos hx]⟩
  · exact ⟨-1, by norm_num, by simp [abs_of_pos hx]⟩

private lemma inward_convex (x : ℝ) : Convex ℝ (inward x) := by
  intro u hu v hv a b ha hb hab
  change |a * u + b * v| ≤ 1 ∧ x * (a * u + b * v) = -|x|
  constructor
  · calc |a * u + b * v|
      _ ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb)
      _ = 1 := by linarith
  · calc x * (a * u + b * v)
      _ = a * (x * u) + b * (x * v) := by ring
      _ = a * (-|x|) + b * (-|x|) := by rw [hu.2, hv.2]
      _ = -|x| := by rw [← add_mul, hab, one_mul]

private lemma inward_closed_graph : IsClosed {p : ℝ × ℝ | p.2 ∈ inward p.1} :=
  (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_fst.mul continuous_snd) (continuous_abs.comp continuous_fst).neg)

private theorem inward_marchaud : IsMarchaudMap inward := by
  apply isMarchaudMap_of_isClosed_graph (C := 1) inward_nonempty inward_convex inward_closed_graph
  intro x v hv
  change |v| ≤ (1 : ℝ) * (1 + ‖x‖)
  linarith [hv.1, norm_nonneg x]

-- The switching fiber is an interval, rather than a disguised singleton field.
example : inward 0 = Icc (-1) 1 := by
  ext v
  simp [inward, abs_le]

-- Original correspondence data force the actual selected solution from zero to slide at zero.
example {t : ℝ} (ht : 0 ≤ t) : inward_marchaud.solution 0 0 t = 0 := by
  have hspec := inward_marchaud.solution_spec 0 0
  have hd : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) t),
      ∃ v, HasDerivAt (inward_marchaud.solution 0 0) v r ∧
        (0 < ‖inward_marchaud.solution 0 0 r‖ →
          inner ℝ (inward_marchaud.solution 0 0 r) v ≤ 0) := by
    have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hr ↦ hr.1
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hspec.2.2.2.2]
      with r ⟨v, hv, hmem⟩
    refine ⟨v, hv, fun _ ↦ ?_⟩
    rw [Real.inner_apply, hmem.2]
    exact neg_nonpos.mpr (abs_nonneg _)
  have hbound := norm_le_of_absolutelyContinuousOnInterval_ae_inner_nonpos ht
    (hspec.2.1 t ht) (le_refl 0) (by simp [hspec.1]) hd t (right_mem_Icc.mpr ht)
  exact norm_le_zero_iff.mp hbound

private def badInward (x : ℝ) : Set ℝ := {v | (v = 1 ∨ v = -1) ∧ x * v = -|x|}

private lemma badInward_nonempty (x : ℝ) : (badInward x).Nonempty := by
  rcases le_or_gt x 0 with hx | hx
  · exact ⟨1, Or.inl rfl, by simp [abs_of_nonpos hx]⟩
  · exact ⟨-1, Or.inr rfl, by simp [abs_of_pos hx]⟩

private lemma badInward_closed_graph : IsClosed {p : ℝ × ℝ | p.2 ∈ badInward p.1} := by
  have h₁ : IsClosed {p : ℝ × ℝ | p.2 = 1} := isClosed_eq continuous_snd continuous_const
  have h₂ : IsClosed {p : ℝ × ℝ | p.2 = -1} := isClosed_eq continuous_snd continuous_const
  exact (h₁.union h₂).inter
    (isClosed_eq (continuous_fst.mul continuous_snd) (continuous_abs.comp continuous_fst).neg)

private lemma badInward_bound (x v : ℝ) (hv : v ∈ badInward x) : ‖v‖ ≤ 1 := by
  rcases hv.1 with rfl | rfl <;> norm_num

private lemma badInward_upper : UpperHemicontinuous badInward := by
  rw [upperHemicontinuous_iff]
  intro x
  apply upperHemicontinuousAt_of_isClosed_graph_of_eventually_subset_isCompact
    badInward_closed_graph (isCompact_closedBall (0 : ℝ) 1)
  exact .of_forall fun y v hv ↦ by
    simpa only [mem_closedBall, dist_zero_right] using badInward_bound y v hv

private lemma badInward_no_solution : ¬ ∃ γ : ℝ → ℝ,
    γ 0 = 0 ∧ AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∃ v, HasDerivAt γ v t ∧ v ∈ badInward (γ t) := by
  rintro ⟨γ, hγ0, hAC, hvel⟩
  have hd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ∃ v, HasDerivAt γ v t ∧ (0 < ‖γ t‖ → inner ℝ (γ t) v ≤ 0) := by
    filter_upwards [hvel] with t ⟨v, hv, hmem⟩
    refine ⟨v, hv, fun _ ↦ ?_⟩
    rw [Real.inner_apply, hmem.2]
    exact neg_nonpos.mpr (abs_nonneg _)
  have hbound := norm_le_of_absolutelyContinuousOnInterval_ae_inner_nonpos zero_le_one
    hAC (le_refl 0) (by simp [hγ0]) hd
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, γ t = 0 :=
    fun t ht ↦ norm_le_zero_iff.mp (hbound t ht)
  have hne₀ : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne₁ : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  have hfalse : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), False := by
    filter_upwards [hvel, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hne₀, ae_restrict_of_ae hne₁] with t ⟨v, hv, hmem⟩ ht ht₀ ht₁
    have hd0 : HasDerivAt γ 0 t := by
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' ht₀) (ht.2.lt_of_ne ht₁)] with r hr
      exact hzero r (Ioo_subset_Icc_self hr)
    have hv0 : v = 0 := hv.unique hd0
    rcases hmem.1 with hv1 | hv1 <;> linarith
  have hm := (ae_iff).mp hfalse
  norm_num [Measure.restrict_apply_univ] at hm

-- Closed, nonempty, bounded, upper-hemicontinuous values can still have no AC path
-- if convexity is omitted: the two switching velocities cannot sustain a path from zero.
example : UpperHemicontinuous badInward ∧
    (∀ x : ℝ, (badInward x).Nonempty) ∧
    (∀ x : ℝ, IsClosed (badInward x)) ∧
    (∀ x v : ℝ, v ∈ badInward x → ‖v‖ ≤ 1) ∧
    ¬ ∃ γ : ℝ → ℝ, γ 0 = 0 ∧ AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∃ v, HasDerivAt γ v t ∧ v ∈ badInward (γ t) :=
  ⟨badInward_upper, badInward_nonempty,
    fun _x ↦ badInward_closed_graph.preimage (continuous_const.prodMk continuous_id),
    badInward_bound, badInward_no_solution⟩

end OptimizationDynamicsTest.DifferentialInclusion
