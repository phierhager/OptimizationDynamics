/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Nonautonomous
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Global
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Invariance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Actual nonautonomous inclusion paths with unbounded time coefficients -/

noncomputable section

open Filter MeasureTheory Set ODE
open scoped Topology

namespace OptimizationDynamicsTest.NonautonomousInclusion

private lemma norm_time_bound {a b t : ℝ} (ht : t ∈ Icc a b) :
    ‖t‖ ≤ max ‖a‖ ‖b‖ := by
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_left ‖a‖ ‖b‖)).trans ((neg_abs_le a).trans ht.1)
  · exact ht.2.trans ((le_abs_self b).trans (le_max_right _ _))

private theorem growth_graph : IsClosed {q : (ℝ × ℝ) × ℝ | q.2 ∈ ({q.1.1 * q.1.2} : Set ℝ)} :=
  isClosed_eq continuous_snd ((continuous_fst.comp continuous_fst).mul
    (continuous_snd.comp continuous_fst))

private theorem growth_bound (a b : ℝ) : ∃ C : NNReal,
    ∀ t ∈ Icc a b, ∀ x v : ℝ, v ∈ ({t * x} : Set ℝ) →
      ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖) := by
  refine ⟨⟨max ‖a‖ ‖b‖, (norm_nonneg a).trans (le_max_left _ _)⟩, ?_⟩
  intro t ht x v hv
  rw [mem_singleton_iff] at hv
  rw [hv, norm_mul]
  change ‖t‖ * ‖x‖ ≤ max ‖a‖ ‖b‖ * (1 + ‖x‖)
  exact mul_le_mul (norm_time_bound ht) (by linarith) (norm_nonneg x)
    ((norm_nonneg a).trans (le_max_left _ _))

private def trajectory (s x₀ : ℝ) : ℝ → ℝ :=
  nonautonomousDifferentialInclusionSolution (fun t x ↦ singleton_nonempty (t * x))
    (fun t x ↦ convex_singleton (t * x)) growth_graph growth_bound s x₀

private theorem trajectory_spec (s x₀ : ℝ) :
    trajectory s x₀ s = x₀ ∧ (∀ T ≥ s, AbsolutelyContinuousOnInterval (trajectory s x₀) s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K (trajectory s x₀) (Icc s T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici s),
        ∃ v, HasDerivAt (trajectory s x₀) v t ∧ v ∈ ({t * trajectory s x₀ t} : Set ℝ) :=
  nonautonomousDifferentialInclusionSolution_spec _ _ growth_graph growth_bound s x₀

private def coefficient (t : ℝ) : ℝ →L[ℝ] ℝ := t • ContinuousLinearMap.id ℝ ℝ

private theorem growth_hyp :
    IsLocallyCaratheodoryLipschitz (fun t x ↦ coefficient t x + 0) (fun t ↦ ‖coefficient t‖) :=
  isLocallyCaratheodoryLipschitz_affine
    (by unfold coefficient; exact (by fun_prop : Continuous _).locallyIntegrable)
    (locallyIntegrable_zero (ε'' := ℝ))

private def growth (s x₀ t : ℝ) : ℝ := Real.exp ((t ^ 2 - s ^ 2) / 2) * x₀

private lemma growth_ac (s x₀ a b : ℝ) : AbsolutelyContinuousOnInterval (growth s x₀) a b := by
  have hF : ContDiff ℝ 1 (growth s x₀) :=
    (Real.contDiff_exp.comp (((contDiff_id.pow 2).sub contDiff_const).div_const 2)).mul
      contDiff_const
  exact hF.contDiffOn.absolutelyContinuousOnInterval

private lemma growth_deriv (s x₀ t : ℝ) :
    HasDerivAt (growth s x₀) (coefficient t (growth s x₀ t) + 0) t := by
  have hd := ((((hasDerivAt_id t).pow 2).sub_const (s ^ 2)).div_const 2).exp.mul_const x₀
  apply hd.congr_deriv
  simp [growth, coefficient]
  ring

-- This identifies the actual path selected by raw inclusion existence, from any initial time.
example {s t : ℝ} (hst : s ≤ t) (x₀ : ℝ) :
    trajectory s x₀ t = Real.exp ((t ^ 2 - s ^ 2) / 2) * x₀ := by
  have hspec := trajectory_spec s x₀
  have hd : ∀ᵐ r ∂volume.restrict (Icc s t),
      HasDerivAt (trajectory s x₀) (coefficient r (trajectory s x₀ r) + 0) r := by
    have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hspec.2.2.2]
      with r ⟨v, hv, hmem⟩
    rw [mem_singleton_iff] at hmem
    simpa only [hmem, coefficient, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, add_zero] using hv
  have heq := (growth_hyp.on_Icc hst).eqOn_of_ae_hasDerivAt_of_eq
    (left_mem_Icc.mpr hst) (hspec.2.1 t hst) (growth_ac s x₀ s t) hd
    (.of_forall (growth_deriv s x₀))
    (by simpa only [growth, sub_self, zero_div, Real.exp_zero, one_mul] using hspec.1)
  exact heq (right_mem_Icc.mpr hst)

-- No coefficient uniform on the whole time line could prove this example.
example : ¬ ∃ C : NNReal, ∀ t x v : ℝ, v ∈ ({t * x} : Set ℝ) →
    ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖) := by
  rintro ⟨C, hC⟩
  have hh := hC (2 * C + 1) 1 (2 * C + 1) (by simp)
  rw [Real.norm_of_nonneg (by positivity), norm_one] at hh
  linarith

private def inward (t x : ℝ) : Set ℝ := {v | |v| ≤ 1 + t ^ 2 ∧ x * v ≤ 0}

private lemma inward_nonempty (t x : ℝ) : (inward t x).Nonempty :=
  ⟨0, by simpa only [abs_zero] using (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity), by simp⟩

private lemma inward_convex (t x : ℝ) : Convex ℝ (inward t x) := by
  intro u hu v hv a b ha hb hab
  change |a * u + b * v| ≤ 1 + t ^ 2 ∧ x * (a * u + b * v) ≤ 0
  constructor
  · calc |a * u + b * v|
      _ ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 + t ^ 2) + b * (1 + t ^ 2) := add_le_add
        (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb)
      _ = 1 + t ^ 2 := by rw [← add_mul, hab, one_mul]
  · calc x * (a * u + b * v)
      _ = a * (x * u) + b * (x * v) := by ring
      _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu.2)
        (mul_nonpos_of_nonneg_of_nonpos hb hv.2)

private lemma inward_graph : IsClosed {q : (ℝ × ℝ) × ℝ | q.2 ∈ inward q.1.1 q.1.2} :=
  (isClosed_le (continuous_abs.comp continuous_snd)
    (continuous_const.add ((continuous_fst.comp continuous_fst).pow 2))).inter
    (isClosed_le ((continuous_snd.comp continuous_fst).mul continuous_snd) continuous_const)

private lemma inward_bound (a b : ℝ) : ∃ C : NNReal,
    ∀ t ∈ Icc a b, ∀ x v : ℝ, v ∈ inward t x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖) := by
  let M := max ‖a‖ ‖b‖
  have hM : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  refine ⟨⟨1 + M ^ 2, by positivity⟩, ?_⟩
  intro t ht x v hv
  have htM := norm_time_bound ht
  have hsq : t ^ 2 ≤ M ^ 2 := by
    have hs := (sq_le_sq₀ (norm_nonneg t) hM).mpr htM
    simpa only [Real.norm_eq_abs, sq_abs] using hs
  change |v| ≤ (1 + M ^ 2) * (1 + ‖x‖)
  calc |v| ≤ 1 + t ^ 2 := hv.1
    _ ≤ 1 + M ^ 2 := by linarith
    _ ≤ (1 + M ^ 2) * (1 + ‖x‖) := by nlinarith [norm_nonneg x, sq_nonneg M]

-- A genuinely multivalued fiber varies with time and permits a sliding path.
example (t : ℝ) : inward t 0 = Icc (-(1 + t ^ 2)) (1 + t ^ 2) := by
  ext v
  simp [inward, abs_le]

-- The actual selected path from zero stays zero, despite the nontrivial time-dependent fibers.
example {s t : ℝ} (hst : s ≤ t) :
    nonautonomousDifferentialInclusionSolution inward_nonempty inward_convex inward_graph
      inward_bound s 0 t = 0 := by
  let γ := nonautonomousDifferentialInclusionSolution inward_nonempty inward_convex inward_graph
    inward_bound s 0
  have hspec := nonautonomousDifferentialInclusionSolution_spec
    inward_nonempty inward_convex inward_graph inward_bound s 0
  have hd : ∀ᵐ r ∂volume.restrict (Icc s t),
      ∃ v, HasDerivAt γ v r ∧ (0 < ‖γ r‖ → inner ℝ (γ r) v ≤ 0) := by
    have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hspec.2.2.2]
      with r ⟨v, hv, hmem⟩
    exact ⟨v, hv, fun _ ↦ by rw [Real.inner_apply]; exact hmem.2⟩
  have hbound := norm_le_of_absolutelyContinuousOnInterval_ae_inner_nonpos hst
    (hspec.2.1 t hst) (le_refl 0) (by simp [hspec.1]) hd t (right_mem_Icc.mpr hst)
  exact norm_le_zero_iff.mp hbound

end OptimizationDynamicsTest.NonautonomousInclusion
