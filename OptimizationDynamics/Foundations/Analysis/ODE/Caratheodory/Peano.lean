/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/CaratheodoryPeano.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ad]).
Changes: native simple-function superposition, native continuous-map compactness,
shared local Schauder and AC calculus, and a public proved existence-based constructor.
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Foundations.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
import OptimizationDynamics.Foundations.Topology.FixedPoint.CompactImage
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance

/-! # Bounded Carathéodory–Peano existence and signed integral comparison

An integrable bound on the field values replaces spatial Lipschitz continuity.
On proper real normed spaces, dominated convergence, Arzelà–Ascoli and the existing
Schauder theorem construct solutions from the field data. They need not be unique.
Coupled L² bounds derive the integrable coefficients of measurable feedback fields.
Signed L¹ comparison estimates use two-point increments or appropriate derivatives.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

section Helpers

private lemma integrableOn_mul_continuousOn_Icc {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) :=
  hk.mul_continuousOn hu isCompact_Icc

private lemma intervalIntegrable_of_integrableOn_uIcc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b)) (hc : c ∈ Icc a b)
    (hd : d ∈ Icc a b) : IntervalIntegrable g volume c d :=
  intervalIntegrable_iff.mpr (hg.mono_set (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hc hd)))

private lemma memLp_max_zero {u : ℝ → ℝ} {p : ENNReal} {μ : Measure ℝ} (hu : MemLp u p μ) :
    MemLp (fun t ↦ max (u t) 0) p μ :=
  hu.norm.mono' (hu.aestronglyMeasurable.sup aestronglyMeasurable_const) <|
    Eventually.of_forall fun t ↦ by
      rcases le_total (u t) 0 with h | h
      · rw [max_eq_right h, Real.norm_eq_abs, abs_zero]; exact norm_nonneg _
      · rw [max_eq_left h]

private lemma neZero_volume_restrict_Icc {a b : ℝ} (hab : a < b) :
    NeZero (volume.restrict (Icc a b)) := by
  refine ⟨fun h0 ↦ ?_⟩
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Icc a b)) h0
  have hle : b ≤ a := by simpa [Real.volume_Icc] using h1
  exact not_lt_of_ge hle hab

end Helpers

/-! ### Bounded Carathéodory vector fields and Nemytskii composition -/

section CaratheodoryBounded

variable {E : Type*} [NormedAddCommGroup E]

/-- A vector field `f : ℝ → E → E` is **bounded Carathéodory** on `[a, b]` with majorant
`m : ℝ → ℝ` if `a ≤ b`, `m ∈ L¹([a, b])`, each section `t ↦ f t x` is a.e. strongly measurable on
`[a, b]`, `x ↦ f t x` is continuous for a.e. `t ∈ [a, b]`, and `‖f t x‖ ≤ m t` for all `x : E`
and a.e. `t ∈ [a, b]`. See [paperlib2026ad]. -/
@[expose, cite paperlib2026ad "IsCaratheodoryBoundedOn"]
def IsCaratheodoryBoundedOn (f : ℝ → E → E) (a b : ℝ) (m : ℝ → ℝ) : Prop :=
  a ≤ b ∧ IntegrableOn m (Icc a b) ∧
    (∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc a b))) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), Continuous (f t)) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x : E, ‖f t x‖ ≤ m t)

/-- Definitional unfolding of `ODE.IsCaratheodoryBoundedOn`. -/
theorem isCaratheodoryBoundedOn_def (f : ℝ → E → E) (a b : ℝ) (m : ℝ → ℝ) :
    IsCaratheodoryBoundedOn f a b m =
      (a ≤ b ∧ IntegrableOn m (Icc a b) ∧
        (∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc a b))) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), Continuous (f t)) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x : E, ‖f t x‖ ≤ m t)) := rfl

@[simp, grind =]
theorem isCaratheodoryBoundedOn_iff (f : ℝ → E → E) (a b : ℝ) (m : ℝ → ℝ) :
    IsCaratheodoryBoundedOn f a b m ↔
      a ≤ b ∧ IntegrableOn m (Icc a b) ∧
        (∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc a b))) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), Continuous (f t)) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x : E, ‖f t x‖ ≤ m t) := Iff.rfl

section Accessors

variable {f : ℝ → E → E} {a b : ℝ} {m : ℝ → ℝ}

theorem IsCaratheodoryBoundedOn.le (hf : IsCaratheodoryBoundedOn f a b m) : a ≤ b := hf.1

theorem IsCaratheodoryBoundedOn.integrableOn_bound (hf : IsCaratheodoryBoundedOn f a b m) :
    IntegrableOn m (Icc a b) := hf.2.1

theorem IsCaratheodoryBoundedOn.aestronglyMeasurable (hf : IsCaratheodoryBoundedOn f a b m)
    (x : E) : AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc a b)) := hf.2.2.1 x

theorem IsCaratheodoryBoundedOn.ae_continuous (hf : IsCaratheodoryBoundedOn f a b m) :
    ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (f t) := hf.2.2.2.1

theorem IsCaratheodoryBoundedOn.ae_norm_le (hf : IsCaratheodoryBoundedOn f a b m) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x : E, ‖f t x‖ ≤ m t := hf.2.2.2.2

/-- **Automatic a.e. nonnegativity of the Carathéodory majorant**: `0 ≤ ‖f t 0‖ ≤ m t` a.e. -/
theorem IsCaratheodoryBoundedOn.ae_nonneg (hf : IsCaratheodoryBoundedOn f a b m) :
    ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ m t :=
  hf.ae_norm_le.mono fun t ht ↦ (norm_nonneg (f t 0)).trans (ht 0)

/-- Nonnegativity of `∫ t in Icc a b, m t` for a bounded Carathéodory majorant. -/
theorem IsCaratheodoryBoundedOn.setIntegral_bound_nonneg (hf : IsCaratheodoryBoundedOn f a b m) :
    0 ≤ ∫ t in Icc a b, m t :=
  setIntegral_nonneg_of_ae_restrict hf.ae_nonneg

/-- Enlarging the integrable majorant a.e. preserves `ODE.IsCaratheodoryBoundedOn`. -/
theorem IsCaratheodoryBoundedOn.mono_bound (hf : IsCaratheodoryBoundedOn f a b m) {m₂ : ℝ → ℝ}
    (hm₂ : IntegrableOn m₂ (Icc a b)) (hle : m ≤ᵐ[volume.restrict (Icc a b)] m₂) :
    IsCaratheodoryBoundedOn f a b m₂ := by
  refine ⟨hf.le, hm₂, hf.aestronglyMeasurable, hf.ae_continuous, ?_⟩
  filter_upwards [hf.ae_norm_le, hle] with t ht htm x using (ht x).trans htm

/-- Restricting a bounded Carathéodory vector field to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsCaratheodoryBoundedOn.mono_Icc (hf : IsCaratheodoryBoundedOn f a b m) {c d : ℝ}
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) : IsCaratheodoryBoundedOn f c d m :=
  ⟨hcd, hf.integrableOn_bound.mono_set hsub,
    fun x ↦ (hf.aestronglyMeasurable x).mono_measure (Measure.restrict_mono hsub le_rfl),
    ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_continuous,
    ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_norm_le⟩

/-- **Carathéodory Nemytskii measurability** along any a.e. strongly measurable curve `x`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "IsCaratheodoryBoundedOn.aestronglyMeasurable_comp"]
theorem IsCaratheodoryBoundedOn.aestronglyMeasurable_comp (hf : IsCaratheodoryBoundedOn f a b m)
    {x : ℝ → E} (hx : AEStronglyMeasurable x (volume.restrict (Icc a b))) :
    AEStronglyMeasurable (fun t ↦ f t (x t)) (volume.restrict (Icc a b)) :=
  hx.apply_of_forall_of_continuousAt hf.aestronglyMeasurable
    (hf.ae_continuous.mono fun _ ht ↦ ht.continuousAt)

/-- **Carathéodory Nemytskii integrability** along any a.e. strongly measurable curve `x`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "Accessors, Nemytskii integrability"]
theorem IsCaratheodoryBoundedOn.integrableOn_comp_of_aestronglyMeasurable
    (hf : IsCaratheodoryBoundedOn f a b m)
    {x : ℝ → E} (hx : AEStronglyMeasurable x (volume.restrict (Icc a b))) :
    IntegrableOn (fun t ↦ f t (x t)) (Icc a b) :=
  hf.integrableOn_bound.mono' (hf.aestronglyMeasurable_comp hx)
    (hf.ae_norm_le.mono fun t ht ↦ ht (x t))

/-- **Carathéodory Nemytskii integrability** along any curve `x : ℝ → E` continuous on `[a, b]`. -/
theorem IsCaratheodoryBoundedOn.integrableOn_comp (hf : IsCaratheodoryBoundedOn f a b m)
    {x : ℝ → E} (hx : ContinuousOn x (Icc a b)) : IntegrableOn (fun t ↦ f t (x t)) (Icc a b) :=
  hf.integrableOn_comp_of_aestronglyMeasurable (hx.aestronglyMeasurable measurableSet_Icc)

/-- Integral norm domination `∫ t in Icc a b, ‖f t (x t)‖ ≤ ∫ t in Icc a b, m t`. -/
theorem IsCaratheodoryBoundedOn.setIntegral_norm_comp_le (hf : IsCaratheodoryBoundedOn f a b m)
    {x : ℝ → E} (hx : AEStronglyMeasurable x (volume.restrict (Icc a b))) :
    (∫ t in Icc a b, ‖f t (x t)‖) ≤ ∫ t in Icc a b, m t :=
  integral_mono_ae (hf.integrableOn_comp_of_aestronglyMeasurable hx).norm hf.integrableOn_bound
    (hf.ae_norm_le.mono fun t ht ↦ ht (x t))

end Accessors
end CaratheodoryBounded

/-! ### Coupled $L^2$ superposition bridges -/

section CoupledL2Bridge

section ScalarProducts

variable {u v : ℝ → ℝ} {a b : ℝ}

/-- On `[a, b]`, if `u, v ∈ L²([a, b])`, then `t ↦ u t * (1 + v t)` is integrable on `[a, b]`. -/
theorem integrableOn_mul_one_add_of_memLp_two (hu : MemLp u 2 (volume.restrict (Icc a b)))
    (hv : MemLp v 2 (volume.restrict (Icc a b))) :
    IntegrableOn (fun t ↦ u t * (1 + v t)) (Icc a b) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  exact hu.integrable_mul ((memLp_const (1 : ℝ)).add hv)

/-- Open-interval variant of `ODE.integrableOn_mul_one_add_of_memLp_two` on `Ioo a b`. -/
theorem integrableOn_mul_one_add_of_memLp_two_Ioo (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun t ↦ u t * (1 + v t)) (Ioo a b) := by
  rw [IntegrableOn, restrict_Ioo_eq_restrict_Icc]
  rw [restrict_Ioo_eq_restrict_Icc] at hu hv
  exact integrableOn_mul_one_add_of_memLp_two hu hv

/-- On `[a, b]`, if `u, v ∈ L²([a, b])`, then `t ↦ max (u t) 0 * (1 + max (v t) 0)` is integrable
on `[a, b]`. -/
theorem integrableOn_max_zero_mul_one_add_of_memLp_two (hu : MemLp u 2 (volume.restrict (Icc a b)))
    (hv : MemLp v 2 (volume.restrict (Icc a b))) :
    IntegrableOn (fun t ↦ max (u t) 0 * (1 + max (v t) 0)) (Icc a b) :=
  integrableOn_mul_one_add_of_memLp_two (memLp_max_zero hu) (memLp_max_zero hv)

/-- Open-interval variant of `ODE.integrableOn_max_zero_mul_one_add_of_memLp_two` on `Ioo a b`. -/
theorem integrableOn_max_zero_mul_one_add_of_memLp_two_Ioo
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun t ↦ max (u t) 0 * (1 + max (v t) 0)) (Ioo a b) := by
  rw [IntegrableOn, restrict_Ioo_eq_restrict_Icc]
  rw [restrict_Ioo_eq_restrict_Icc] at hu hv
  exact integrableOn_max_zero_mul_one_add_of_memLp_two hu hv

end ScalarProducts

section CoupledDynamics

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f : ℝ → E → F → E} {g : ℝ → E → F} {a b : ℝ}

/-- **$L^2$ coupled bounded-Carathéodory bridge** for `(t, x) ↦ f t x (g t x)` on `[a, b]`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "isCaratheodoryBoundedOn_comp_of_memLp_two"]
theorem isCaratheodoryBoundedOn_comp_of_memLp_two {m_f m_g : ℝ → ℝ} (hab : a ≤ b)
    (hm_f : MemLp m_f 2 (volume.restrict (Icc a b)))
    (hm_g : MemLp m_g 2 (volume.restrict (Icc a b)))
    (hf_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc a b)))
    (hf_cont : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (uncurry (f t)))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖))
    (hg_meas : ∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc a b)))
    (hg_cont : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (g t))
    (hg_bdd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, ‖g t x‖ ≤ m_g t) :
    IsCaratheodoryBoundedOn (fun t x ↦ f t x (g t x)) a b (fun t ↦ m_f t * (1 + m_g t)) := by
  refine ⟨hab, integrableOn_mul_one_add_of_memLp_two hm_f hm_g, fun x ↦ ?_, ?_, ?_⟩
  · refine (hg_meas x).apply_of_forall_of_continuousAt (fun y ↦ hf_meas x y) ?_
    filter_upwards [hf_cont] with t htc using
      (htc.comp (continuous_const.prodMk continuous_id)).continuousAt
  · filter_upwards [hf_cont, hg_cont] with t htf htg using htf.comp (continuous_id.prodMk htg)
  · filter_upwards [hf_bdd, hg_bdd] with t htf htg x
    have hmf_nn : 0 ≤ m_f t := by
      simpa only [norm_zero, add_zero, mul_one] using (norm_nonneg (f t 0 0)).trans (htf 0 0)
    exact (htf x (g t x)).trans (mul_le_mul_of_nonneg_left (by linarith [htg x]) hmf_nn)

/-- Open-interval variant of `ODE.isCaratheodoryBoundedOn_comp_of_memLp_two` on `Ioo a b`. -/
theorem isCaratheodoryBoundedOn_comp_of_memLp_two_Ioo {m_f m_g : ℝ → ℝ} (hab : a ≤ b)
    (hm_f : MemLp m_f 2 (volume.restrict (Ioo a b)))
    (hm_g : MemLp m_g 2 (volume.restrict (Ioo a b)))
    (hf_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo a b)))
    (hf_cont : ∀ᵐ t ∂volume.restrict (Ioo a b), Continuous (uncurry (f t)))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖))
    (hg_meas : ∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Ioo a b)))
    (hg_cont : ∀ᵐ t ∂volume.restrict (Ioo a b), Continuous (g t))
    (hg_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x, ‖g t x‖ ≤ m_g t) :
    IsCaratheodoryBoundedOn (fun t x ↦ f t x (g t x)) a b (fun t ↦ m_f t * (1 + m_g t)) := by
  rw [restrict_Ioo_eq_restrict_Icc] at hm_f hm_g hf_cont hf_bdd hg_cont hg_bdd
  exact isCaratheodoryBoundedOn_comp_of_memLp_two hab hm_f hm_g
    (fun x y ↦ by rw [← restrict_Ioo_eq_restrict_Icc]; exact hf_meas x y) hf_cont hf_bdd
    (fun x ↦ by rw [← restrict_Ioo_eq_restrict_Icc]; exact hg_meas x) hg_cont hg_bdd

/-- **$L^2$ coupled Lipschitz-Carathéodory bridge** for `(t, x) ↦ f t x (g t x)` on `[a, b]`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "isCaratheodoryLipschitzOn_comp_of_memLp_two"]
theorem isCaratheodoryLipschitzOn_comp_of_memLp_two {l_f l_g : ℝ → ℝ} (hab : a ≤ b)
    (hl_f : MemLp l_f 2 (volume.restrict (Icc a b)))
    (hl_g : MemLp l_g 2 (volume.restrict (Icc a b)))
    (hf_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc a b)))
    (hg_meas : ∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc a b)))
    (hf0_int : IntegrableOn (fun t ↦ f t 0 (g t 0)) (Icc a b))
    (hf_lip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x₁ x₂ y₁ y₂,
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg_lip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x₁ x₂, ‖g t x₁ - g t x₂‖ ≤ l_g t * ‖x₁ - x₂‖) :
    IsCaratheodoryLipschitzOn (fun t x ↦ f t x (g t x)) a b
      (fun t ↦ max (l_f t) 0 * (1 + max (l_g t) 0)) := by
  rw [isCaratheodoryLipschitzOn_iff]
  refine ⟨hab, integrableOn_max_zero_mul_one_add_of_memLp_two hl_f hl_g,
    Eventually.of_forall fun _ ↦ by positivity, fun x ↦ ?_, hf0_int, ?_⟩
  · refine (hg_meas x).apply_of_forall_of_continuousAt (fun y ↦ hf_meas x y) ?_
    filter_upwards [hf_lip] with t htlip
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max (l_f t) 0)) fun y₁ y₂ ↦ ?_
      ).continuous.continuousAt
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
    simpa only [sub_self, norm_zero, zero_add] using (htlip x x y₁ y₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · filter_upwards [hf_lip, hg_lip] with t htf htg x₁ x₂
    have h1 : ‖f t x₁ (g t x₁) - f t x₂ (g t x₂)‖ ≤
        max (l_f t) 0 * (‖x₁ - x₂‖ + ‖g t x₁ - g t x₂‖) :=
      (htf x₁ x₂ (g t x₁) (g t x₂)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : ‖g t x₁ - g t x₂‖ ≤ max (l_g t) 0 * ‖x₁ - x₂‖ :=
      (htg x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    calc ‖f t x₁ (g t x₁) - f t x₂ (g t x₂)‖
      _ ≤ max (l_f t) 0 * (‖x₁ - x₂‖ + ‖g t x₁ - g t x₂‖) := h1
      _ ≤ max (l_f t) 0 * (‖x₁ - x₂‖ + max (l_g t) 0 * ‖x₁ - x₂‖) := by gcongr
      _ = max (l_f t) 0 * (1 + max (l_g t) 0) * ‖x₁ - x₂‖ := by ring

/-- Combined $L^2$ bounded-and-Lipschitz bridge under $L^2$ majorants `m_f, m_g` and $L^2$
Lipschitz moduli `l_f, l_g` on `[a, b]`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "isCaratheodoryLipschitzOn_comp_of_memLp_two_bound"]
theorem isCaratheodoryLipschitzOn_comp_of_memLp_two_bound {m_f m_g l_f l_g : ℝ → ℝ} (hab : a ≤ b)
    (hm_f : MemLp m_f 2 (volume.restrict (Icc a b)))
    (hm_g : MemLp m_g 2 (volume.restrict (Icc a b)))
    (hl_f : MemLp l_f 2 (volume.restrict (Icc a b)))
    (hl_g : MemLp l_g 2 (volume.restrict (Icc a b)))
    (hf_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc a b)))
    (hg_meas : ∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc a b)))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖))
    (hg_bdd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, ‖g t x‖ ≤ m_g t)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x₁ x₂ y₁ y₂,
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg_lip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x₁ x₂, ‖g t x₁ - g t x₂‖ ≤ l_g t * ‖x₁ - x₂‖) :
    IsCaratheodoryLipschitzOn (fun t x ↦ f t x (g t x)) a b
      (fun t ↦ max (l_f t) 0 * (1 + max (l_g t) 0)) := by
  have hmeas0 : AEStronglyMeasurable (fun t ↦ f t 0 (g t 0)) (volume.restrict (Icc a b)) := by
    refine (hg_meas 0).apply_of_forall_of_continuousAt (fun y ↦ hf_meas 0 y) ?_
    filter_upwards [hf_lip] with t htlip
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max (l_f t) 0)) fun y₁ y₂ ↦ ?_
      ).continuous.continuousAt
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
    simpa only [sub_self, norm_zero, zero_add] using (htlip 0 0 y₁ y₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine isCaratheodoryLipschitzOn_comp_of_memLp_two hab hl_f hl_g hf_meas hg_meas ?_ hf_lip hg_lip
  refine (integrableOn_mul_one_add_of_memLp_two hm_f hm_g).mono' hmeas0 ?_
  filter_upwards [hf_bdd, hg_bdd] with t htf htg
  have hmf_nn : 0 ≤ m_f t := by
    simpa only [norm_zero, add_zero, mul_one] using (norm_nonneg (f t 0 0)).trans (htf 0 0)
  exact (htf 0 (g t 0)).trans (mul_le_mul_of_nonneg_left (by linarith [htg 0]) hmf_nn)

/-- Open-interval variant of `ODE.isCaratheodoryLipschitzOn_comp_of_memLp_two_bound`. -/
theorem isCaratheodoryLipschitzOn_comp_of_memLp_two_bound_Ioo {m_f m_g l_f l_g : ℝ → ℝ}
    (hab : a ≤ b) (hm_f : MemLp m_f 2 (volume.restrict (Ioo a b)))
    (hm_g : MemLp m_g 2 (volume.restrict (Ioo a b)))
    (hl_f : MemLp l_f 2 (volume.restrict (Ioo a b)))
    (hl_g : MemLp l_g 2 (volume.restrict (Ioo a b)))
    (hf_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo a b)))
    (hg_meas : ∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Ioo a b)))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖))
    (hg_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x, ‖g t x‖ ≤ m_g t)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x₁ x₂ y₁ y₂,
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg_lip : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x₁ x₂, ‖g t x₁ - g t x₂‖ ≤ l_g t * ‖x₁ - x₂‖) :
    IsCaratheodoryLipschitzOn (fun t x ↦ f t x (g t x)) a b
      (fun t ↦ max (l_f t) 0 * (1 + max (l_g t) 0)) := by
  rw [restrict_Ioo_eq_restrict_Icc] at hm_f hm_g hl_f hl_g hf_bdd hg_bdd hf_lip hg_lip
  exact isCaratheodoryLipschitzOn_comp_of_memLp_two_bound hab hm_f hm_g hl_f hl_g
    (fun x y ↦ by rw [← restrict_Ioo_eq_restrict_Icc]; exact hf_meas x y)
    (fun x ↦ by rw [← restrict_Ioo_eq_restrict_Icc]; exact hg_meas x) hf_bdd hg_bdd hf_lip hg_lip

end CoupledDynamics
end CoupledL2Bridge

/-! ### Carathéodory–Peano global existence on proper normed spaces -/

section CaratheodoryPeano

section PicardOperatorHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_intervalIntegral_le_setIntegral {g : ℝ → E} {a b c d : ℝ}
    (hg : IntegrableOn g (Icc a b)) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    ‖∫ s in c..d, g s‖ ≤ ∫ s in Icc a b, ‖g s‖ :=
  intervalIntegral.norm_integral_le_integral_norm_uIoc.trans <|
    setIntegral_mono_set hg.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hd)).eventuallySubset

private noncomputable def peanoPicard {f : ℝ → E → E} {a b t₀ : ℝ} {m : ℝ → ℝ}
    (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E)
    (γ : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t ↦ x₀ + ∫ s in t₀..t.1, f s (IccExtend hf.le γ s), by
    have hfg : IntegrableOn (fun s ↦ f s (IccExtend hf.le γ s)) (Icc a b) :=
      hf.integrableOn_comp γ.continuous.Icc_extend'.continuousOn
    have hsub : IntegrableOn (fun s ↦ f s (IccExtend hf.le γ s)) (uIcc a b) := by
      rw [uIcc_of_le hf.le]; exact hfg
    have hprim := intervalIntegral.continuousOn_primitive_interval hsub
    rw [uIcc_of_le hf.le] at hprim
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hf.le
    have hshift : ∀ t : Icc a b, (∫ s in t₀..t.1, f s (IccExtend hf.le γ s)) =
        (∫ s in a..t.1, f s (IccExtend hf.le γ s)) - ∫ s in a..t₀, f s (IccExtend hf.le γ s) :=
      fun t ↦ (intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_uIcc hfg ha t.2)
        (intervalIntegrable_of_integrableOn_uIcc hfg ha ht₀)).symm
    simp_rw [hshift]
    exact continuous_const.add
      ((hprim.comp_continuous continuous_subtype_val Subtype.prop).sub continuous_const)⟩

private lemma continuous_peanoPicard {f : ℝ → E → E} {a b t₀ : ℝ} {m : ℝ → ℝ}
    (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    Continuous (peanoPicard hf ht₀ x₀) := by
  rw [continuous_iff_seqContinuous]
  intro γseq γ hlim
  have hf_int (u : C(Icc a b, E)) : IntegrableOn (fun s ↦ f s (IccExtend hf.le u s)) (Icc a b) :=
    hf.integrableOn_comp u.continuous.Icc_extend'.continuousOn
  let diff (n : ℕ) (s : ℝ) : ℝ := ‖f s (IccExtend hf.le (γseq n) s) - f s (IccExtend hf.le γ s)‖
  have hdom : Tendsto (fun n ↦ ∫ s in Icc a b, diff n s) atTop (𝓝 (∫ _ in Icc a b, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun s ↦ 2 * m s)
      (fun n ↦ (((hf_int (γseq n)).sub (hf_int γ)).norm).aestronglyMeasurable)
      (hf.integrableOn_bound.const_mul 2) (fun n ↦ ?_) ?_
    · filter_upwards [hf.ae_norm_le] with s hs
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans ((add_le_add (hs _) (hs _)).trans_eq (by ring))
    · filter_upwards [hf.ae_continuous, ae_restrict_mem measurableSet_Icc] with s hsc hs
      have heval :
          Tendsto (fun n ↦ IccExtend hf.le (γseq n) s) atTop (𝓝 (IccExtend hf.le γ s)) := by
        simp only [IccExtend_of_mem hf.le _ hs]
        exact ((continuous_eval_const ⟨s, hs⟩).tendsto γ).comp hlim
      exact tendsto_iff_norm_sub_tendsto_zero.mp ((hsc.tendsto (IccExtend hf.le γ s)).comp heval)
  rw [integral_zero] at hdom
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hdom)
  rw [ContinuousMap.dist_le (integral_nonneg fun _ ↦ norm_nonneg _)]
  intro t; rw [dist_eq_norm]
  change ‖(x₀ + ∫ s in t₀..t.1, f s (IccExtend hf.le (γseq n) s)) -
    (x₀ + ∫ s in t₀..t.1, f s (IccExtend hf.le γ s))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (intervalIntegrable_of_integrableOn_uIcc (hf_int (γseq n)) ht₀ t.2)
    (intervalIntegrable_of_integrableOn_uIcc (hf_int γ) ht₀ t.2)]
  exact norm_intervalIntegral_le_setIntegral ((hf_int (γseq n)).sub (hf_int γ)) ht₀ t.2

private lemma equicontinuous_peanoPicard {f : ℝ → E → E} {a b t₀ : ℝ} {m : ℝ → ℝ}
    (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E)
    {ι : Type*} (g : ι → C(Icc a b, E)) :
    Equicontinuous (fun i ↦ ⇑(peanoPicard hf ht₀ x₀ (g i))) := by
  have hm_u : IntegrableOn m (uIcc a b) := by rw [uIcc_of_le hf.le]; exact hf.integrableOn_bound
  have hprim := intervalIntegral.continuousOn_primitive_interval hm_u
  rw [uIcc_of_le hf.le] at hprim
  let μm : Icc a b → ℝ := fun t ↦ ∫ s in a..t.1, m s
  have hμm_cont : Continuous μm := hprim.comp_continuous continuous_subtype_val Subtype.prop
  have hstep (γ : C(Icc a b, E)) {u v : Icc a b} (huv : u.1 ≤ v.1) :
      dist (peanoPicard hf ht₀ x₀ γ v) (peanoPicard hf ht₀ x₀ γ u) ≤ dist (μm v) (μm u) := by
    have hfg : IntegrableOn (fun s ↦ f s (IccExtend hf.le γ s)) (Icc a b) :=
      hf.integrableOn_comp γ.continuous.Icc_extend'.continuousOn
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hf.le
    rw [dist_eq_norm, Real.dist_eq]
    change ‖(x₀ + ∫ s in t₀..v.1, f s (IccExtend hf.le γ s)) -
      (x₀ + ∫ s in t₀..u.1, f s (IccExtend hf.le γ s))‖ ≤
        |(∫ s in a..v.1, m s) - ∫ s in a..u.1, m s|
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_uIcc hfg ht₀ v.2)
        (intervalIntegrable_of_integrableOn_uIcc hfg ht₀ u.2),
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_uIcc hf.integrableOn_bound ha v.2)
        (intervalIntegrable_of_integrableOn_uIcc hf.integrableOn_bound ha u.2)]
    have hbd : ∀ᵐ s, s ∈ Ioc u.1 v.1 → ‖f s (IccExtend hf.le γ s)‖ ≤ m s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf.ae_norm_le] with s hs hsv
      exact hs ⟨u.2.1.trans hsv.1.le, hsv.2.trans v.2.2⟩ _
    exact (intervalIntegral.norm_integral_le_of_norm_le huv hbd
      (intervalIntegrable_of_integrableOn_uIcc hf.integrableOn_bound u.2 v.2)).trans
      (le_abs_self _)
  intro t₁; rw [Metric.equicontinuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hμm_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun t₂ ht₂ i ↦ ?_⟩
  have hdist : dist (peanoPicard hf ht₀ x₀ (g i) t₁) (peanoPicard hf ht₀ x₀ (g i) t₂) ≤
      dist (μm t₂) (μm t₁) := by
    rcases le_total t₁.1 t₂.1 with h12 | h21
    · rw [dist_comm]; exact hstep (g i) h12
    · rw [dist_comm (μm t₂)]; exact hstep (g i) h21
  exact hdist.trans_lt (hδ_ball ht₂)

end PicardOperatorHelpers

section ProperExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Carathéodory–Peano global existence theorem from any initial time `t₀ ∈ [a, b]`** on a proper
real normed space `E`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "IsCaratheodoryBoundedOn.exists_solution_of_mem_Icc"]
theorem IsCaratheodoryBoundedOn.exists_solution_of_mem_Icc {f : ℝ → E → E} {a b t₀ : ℝ}
    {m : ℝ → ℝ} (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∃ x : ℝ → E, Continuous x ∧ AbsolutelyContinuousOnInterval x a b ∧ x t₀ = x₀ ∧
      (∀ t, x t ∈ closedBall x₀ (∫ s in Icc a b, m s)) ∧
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in t₀..t, f s (x s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt x (f t (x t)) t) := by
  let M : ℝ := ∫ s in Icc a b, m s
  let t₀' : Icc a b := ⟨t₀, ht₀⟩
  let P := peanoPicard hf ht₀ x₀
  have hP_ball (γ : C(Icc a b, E)) (t : Icc a b) : P γ t ∈ closedBall x₀ M := by
    rw [mem_closedBall, dist_eq_norm]
    change ‖(x₀ + ∫ s in t₀..t.1, f s (IccExtend hf.le γ s)) - x₀‖ ≤ M
    rw [add_sub_cancel_left]
    exact (norm_intervalIntegral_le_setIntegral
      (hf.integrableOn_comp γ.continuous.Icc_extend'.continuousOn) ht₀ t.2).trans
      (hf.setIntegral_norm_comp_le (γ.continuous.Icc_extend'.continuousOn.aestronglyMeasurable
        measurableSet_Icc))
  let Cset : Set C(Icc a b, E) := {γ | γ t₀' = x₀ ∧ ∀ t : Icc a b, γ t ∈ closedBall x₀ M}
  have hC_closed : IsClosed Cset := by
    have h2 : {γ : C(Icc a b, E) | ∀ t, γ t ∈ closedBall x₀ M} =
        ⋂ t : Icc a b, (fun γ : C(Icc a b, E) ↦ γ t) ⁻¹' closedBall x₀ M := by ext; simp
    have hball : IsClosed {γ : C(Icc a b, E) | ∀ t, γ t ∈ closedBall x₀ M} := by
      rw [h2]
      exact isClosed_iInter fun t ↦ isClosed_closedBall.preimage (continuous_eval_const t)
    exact (isClosed_eq (continuous_eval_const t₀') continuous_const).inter hball
  have hC_conv : Convex ℝ Cset := fun γ₁ hγ₁ γ₂ hγ₂ c₁ c₂ hc₁ hc₂ hsum ↦
    ⟨by simp [hγ₁.1, hγ₂.1, ← add_smul, hsum],
      fun t ↦ convex_closedBall x₀ M (hγ₁.2 t) (hγ₂.2 t) hc₁ hc₂ hsum⟩
  have hC_ne : Cset.Nonempty :=
    ⟨ContinuousMap.const _ x₀, rfl, fun _ ↦ mem_closedBall_self hf.setIntegral_bound_nonneg⟩
  have hP_maps : MapsTo P Cset Cset := fun γ _ ↦ ⟨by simp [P, peanoPicard, t₀'], hP_ball γ⟩
  have hP_compact : IsCompact (closure (P '' Cset)) := by
    have hrange := ContinuousMap.isCompact_closure_range_of_equicontinuous
      (f := fun γ : Cset ↦ P γ.1)
      (isCompact_closedBall x₀ M) (equicontinuous_peanoPicard hf ht₀ x₀ Subtype.val)
      (fun γ t ↦ hP_ball γ.1 t)
    rwa [image_eq_range P Cset]
  obtain ⟨γ, hγC, hfix⟩ := OptimizationDynamics.schauder_fixedPoint_of_isCompact_closure_image
    hC_conv hC_closed hC_ne hP_maps (continuous_peanoPicard hf ht₀ x₀).continuousOn hP_compact
  let x : ℝ → E := IccExtend hf.le γ
  have hx_cont : Continuous x := γ.continuous.Icc_extend'
  have hfx_int : IntegrableOn (fun s ↦ f s (x s)) (Icc a b) :=
    hf.integrableOn_comp hx_cont.continuousOn
  have hx_sol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in t₀..t, f s (x s) := fun t ht ↦ by
    simpa only [P, peanoPicard, ContinuousMap.coe_mk, x, IccExtend_of_mem hf.le γ ht] using
      congrArg (· ⟨t, ht⟩) hfix.symm
  have hx_from_a : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f s (x s) := fun t ht ↦ by
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hf.le
    rw [hx_sol t ht, hx_sol a ha, add_assoc]
    exact congrArg (x₀ + ·) (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_uIcc hfx_int ht₀ ha)
      (intervalIntegrable_of_integrableOn_uIcc hfx_int ha ht)).symm
  obtain ⟨hx_ac, hx_deriv_Icc⟩ :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hf.le
      hfx_int).mpr hx_from_a
  exact ⟨x, hx_cont, hx_ac, by simpa only [x, IccExtend_of_mem hf.le γ ht₀] using hγC.1,
    fun t ↦ hγC.2 (projIcc a b hf.le t), hx_sol, hx_deriv_Icc,
    by rwa [restrict_Ioo_eq_restrict_Icc]⟩

/-- **Carathéodory–Peano global forward existence theorem on `[a, b]`** on a proper normed space. -/
theorem IsCaratheodoryBoundedOn.exists_solution {f : ℝ → E → E} {a b : ℝ} {m : ℝ → ℝ}
    (hf : IsCaratheodoryBoundedOn f a b m) (x₀ : E) :
    ∃ x : ℝ → E, Continuous x ∧ AbsolutelyContinuousOnInterval x a b ∧ x a = x₀ ∧
      (∀ t, x t ∈ closedBall x₀ (∫ s in Icc a b, m s)) ∧
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt x (f t (x t)) t) :=
  hf.exists_solution_of_mem_Icc (left_mem_Icc.mpr hf.le) x₀

/-- A solution selected from the public proved existence theorem. This differs from
[paperlib2026ad] by exposing an actual chosen curve from any initial time, without a
uniqueness claim or a supplied trajectory. -/
@[expose, cite paperlib2026ad "ProperExistence" (relation := adapted)]
noncomputable def IsCaratheodoryBoundedOn.solution {f : ℝ → E → E} {a b t₀ : ℝ}
    {m : ℝ → ℝ} (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ℝ → E := (hf.exists_solution_of_mem_Icc ht₀ x₀).choose

/-- The selected Peano curve is continuous on the whole real line. -/
theorem IsCaratheodoryBoundedOn.solution_continuous {f : ℝ → E → E} {a b t₀ : ℝ}
    {m : ℝ → ℝ} (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    Continuous (hf.solution ht₀ x₀) :=
  (hf.exists_solution_of_mem_Icc ht₀ x₀).choose_spec.1

/-- The selected curve is absolutely continuous on the original time interval. -/
theorem IsCaratheodoryBoundedOn.solution_absolutelyContinuousOnInterval
    {f : ℝ → E → E} {a b t₀ : ℝ} {m : ℝ → ℝ} (hf : IsCaratheodoryBoundedOn f a b m)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) : AbsolutelyContinuousOnInterval (hf.solution ht₀ x₀) a b :=
  (hf.exists_solution_of_mem_Icc ht₀ x₀).choose_spec.2.1

/-- The selected curve has the prescribed value at the given initial time. -/
@[simp]
theorem IsCaratheodoryBoundedOn.solution_initial {f : ℝ → E → E} {a b t₀ : ℝ}
    {m : ℝ → ℝ} (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    hf.solution ht₀ x₀ t₀ = x₀ :=
  (hf.exists_solution_of_mem_Icc ht₀ x₀).choose_spec.2.2.1

/-- The selected curve stays in the ball given by the integrated field bound. -/
theorem IsCaratheodoryBoundedOn.solution_mem_closedBall {f : ℝ → E → E} {a b t₀ : ℝ}
    {m : ℝ → ℝ} (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) (t : ℝ) :
    hf.solution ht₀ x₀ t ∈ closedBall x₀ (∫ s in Icc a b, m s) :=
  (hf.exists_solution_of_mem_Icc ht₀ x₀).choose_spec.2.2.2.1 t

/-- The selected curve satisfies the original integral equation on the time interval. -/
theorem IsCaratheodoryBoundedOn.solution_eq_add_intervalIntegral {f : ℝ → E → E}
    {a b t₀ : ℝ} {m : ℝ → ℝ} (hf : IsCaratheodoryBoundedOn f a b m)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    hf.solution ht₀ x₀ t = x₀ + ∫ s in t₀..t, f s (hf.solution ht₀ x₀ s) :=
  (hf.exists_solution_of_mem_Icc ht₀ x₀).choose_spec.2.2.2.2.1 t ht

/-- **Actual non-Lipschitz Carathéodory trajectory.** The selected curve solves the
original ODE almost everywhere. This differs from the existential output in [paperlib2026ad]
by specifying the actual curve chosen from proved existence; no solution is an input. -/
@[main_result, cite paperlib2026ad "ProperExistence" (relation := adapted)]
theorem IsCaratheodoryBoundedOn.solution_ae_hasDerivAt {f : ℝ → E → E} {a b t₀ : ℝ}
    {m : ℝ → ℝ} (hf : IsCaratheodoryBoundedOn f a b m) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (hf.solution ht₀ x₀) (f t (hf.solution ht₀ x₀ t)) t :=
  (hf.exists_solution_of_mem_Icc ht₀ x₀).choose_spec.2.2.2.2.2.1

end ProperExistence

section BoundedMajorantRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is bounded Carathéodory on `[a, b]` with `m ≤ C` a.e., every continuous integral
solution `x` on `[a, b]` is `Real.toNNReal C`-Lipschitz on `[a, b]`. -/
theorem IsCaratheodoryBoundedOn.lipschitzOnWith_of_eq_add_intervalIntegral
    {f : ℝ → E → E} {x : ℝ → E} {a b C : ℝ} {m : ℝ → ℝ} {x₀ : E}
    (hf : IsCaratheodoryBoundedOn f a b m) (hmC : ∀ᵐ t ∂volume.restrict (Icc a b), m t ≤ C)
    (hx : ContinuousOn x (Icc a b)) (hsol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s)) :
    LipschitzOnWith (Real.toNNReal C) x (Icc a b) := by
  have hf_x := hf.integrableOn_comp hx
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hf.le
  have hord {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      dist (x v) (x u) ≤ (Real.toNNReal C : ℝ) * dist v u := by
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv), hsol v hv, hsol u hu,
      add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_uIcc hf_x ha hv)
        (intervalIntegrable_of_integrableOn_uIcc hf_x ha hu)]
    have hbd : ∀ᵐ s, s ∈ Ioc u v → ‖f s (x s)‖ ≤ (Real.toNNReal C : ℝ) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf.ae_norm_le,
        (ae_restrict_iff' measurableSet_Icc).mp hmC] with s hsn hsm hsv
      have hs_Icc : s ∈ Icc a b := ⟨hu.1.trans hsv.1.le, hsv.2.trans hv.2⟩
      exact (hsn hs_Icc (x s)).trans ((hsm hs_Icc).trans (le_max_left C 0))
    exact (intervalIntegral.norm_integral_le_of_norm_le huv hbd intervalIntegrable_const).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rcases le_total t₂ t₁ with h21 | h12
  · exact hord ht₂ ht₁ h21
  · rw [dist_comm (x t₁), dist_comm t₁]; exact hord ht₁ ht₂ h12

/-- Under `m ≤ C` a.e. on `[a, b]` in a Banach space, every continuous integral solution `x`
satisfies `‖deriv x t‖ ≤ max C 0` for a.e. `t ∈ [a, b]`. -/
theorem IsCaratheodoryBoundedOn.ae_norm_deriv_le_of_eq_add_intervalIntegral [CompleteSpace E]
    {f : ℝ → E → E} {x : ℝ → E} {a b C : ℝ} {m : ℝ → ℝ} {x₀ : E}
    (hf : IsCaratheodoryBoundedOn f a b m) (hmC : ∀ᵐ t ∂volume.restrict (Icc a b), m t ≤ C)
    (hx : ContinuousOn x (Icc a b)) (hsol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ‖deriv x t‖ ≤ max C 0 := by
  have hxa : x a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hsol a (left_mem_Icc.mpr hf.le)
  have hsol' : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f s (x s) :=
    fun t ht ↦ by rw [hxa]; exact hsol t ht
  have hderiv := ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hf.le (hf.integrableOn_comp hx)).mpr hsol').2
  filter_upwards [hderiv, hf.ae_norm_le, hmC] with t htd htn htm
  rw [htd.deriv]; exact (htn (x t)).trans (htm.trans (le_max_left C 0))

end BoundedMajorantRegularity
end CaratheodoryPeano

/-! ### Signed $L^1$ differential and two-point integral Grönwall comparison theorems -/

section SignedL1Gronwall

variable {e α β : ℝ → ℝ} {a b : ℝ}

/-- **Two-point signed $L^1$ integral Grönwall comparison theorem**: if `e` is continuous on
`[a, b]`, `α, β ∈ L¹([a, b])` (with **no sign assumption** on `α` or `β`), and
`e t - e s ≤ ∫ τ in s..t, (β τ * e τ + α τ)` whenever `a ≤ s ≤ t ≤ b`, then for every `t ∈ [a, b]`,
`e t ≤ e a * Real.exp (∫ τ in a..t, β τ) + ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ)`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "le_add_integral_exp_of_sub_le_integral_l1"]
theorem le_add_integral_exp_of_sub_le_integral_l1 (he : ContinuousOn e (Icc a b))
    (hα : IntegrableOn α (Icc a b)) (hβ : IntegrableOn β (Icc a b))
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → e t - e s ≤ ∫ τ in s..t, (β τ * e τ + α τ)) :
    ∀ t ∈ Icc a b,
      e t ≤ e a * Real.exp (∫ τ in a..t, β τ) + ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) := by
  intro t₀ ht₀
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hβ_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hβ
  let B : ℝ → ℝ := fun r ↦ ∫ τ in a..r, β τ
  have hB_ac := hβ_i.absolutelyContinuousOnInterval_intervalIntegral_banach left_mem_uIcc
  have hB_cont : ContinuousOn B (Icc a b) := uIcc_of_le hab ▸ hB_ac.continuousOn
  let g : ℝ → ℝ := fun s ↦ α s * Real.exp (-B s)
  have hg : IntegrableOn g (Icc a b) :=
    integrableOn_mul_continuousOn_Icc hα (Real.continuous_exp.comp_continuousOn hB_cont.neg)
  have hg_i : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  let G : ℝ → ℝ := fun r ↦ ∫ s in a..r, g s
  let y : ℝ → ℝ := fun r ↦ Real.exp (B r) * (e a + G r)
  have hy_ac : AbsolutelyContinuousOnInterval y a b :=
    (hB_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).mul
      (((LipschitzWith.const (e a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hg_i.absolutelyContinuousOnInterval_intervalIntegral_banach left_mem_uIcc))
  have hy_cont : ContinuousOn y (Icc a b) := uIcc_of_le hab ▸ hy_ac.continuousOn
  have hy_rhs : y t₀ = e a * Real.exp (∫ τ in a..t₀, β τ) +
      ∫ s in a..t₀, α s * Real.exp (∫ τ in s..t₀, β τ) := by
    dsimp only [y, G, g]
    rw [mul_add, mul_comm (Real.exp (B t₀)) (e a), ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht₀.1] at hs
    have hsub_B : (∫ τ in s..t₀, β τ) = B t₀ - B s :=
      (intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_integrableOn_uIcc hβ ha_mem ht₀)
        (intervalIntegrable_of_integrableOn_uIcc hβ ha_mem ⟨hs.1, hs.2.trans ht₀.2⟩)).symm
    rw [hsub_B, sub_eq_add_neg, Real.exp_add]; ring
  have hy_deriv : ∀ᵐ τ, τ ∈ Icc a b → deriv y τ = β τ * y τ + α τ := by
    filter_upwards [hβ_i.ae_hasDerivAt_integral, hg_i.ae_hasDerivAt_integral] with τ hdB hdG hτ
    have hτ_u : τ ∈ uIcc a b := uIcc_of_le hab ▸ hτ
    have hd_y : HasDerivAt y
        (Real.exp (B τ) * β τ * (e a + G τ) + Real.exp (B τ) * (α τ * Real.exp (-B τ))) τ :=
      ((hdB hτ_u a left_mem_uIcc).exp.mul
        ((hdG hτ_u a left_mem_uIcc).const_add (e a))).congr_deriv (by dsimp only [B, G, g])
    rw [hd_y.deriv]
    have hexp_cancel : Real.exp (B τ) * Real.exp (-B τ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [y]; linear_combination α τ * hexp_cancel
  have hy_inc : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≤ r →
      y r - y s = ∫ τ in s..r, (β τ * y τ + α τ) := by
    intro s hs r hr hsr
    have hy_sr : AbsolutelyContinuousOnInterval y s r :=
      hy_ac.mono (by rw [uIcc_of_le hsr, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 hr.2)
    have hcongr : ∀ᵐ τ, τ ∈ uIoc s r → β τ * y τ + α τ = deriv y τ := by
      filter_upwards [hy_deriv] with τ hτ hτ_sr
      rw [uIoc_of_le hsr] at hτ_sr
      exact (hτ ⟨hs.1.trans hτ_sr.1.le, hτ_sr.2.trans hr.2⟩).symm
    rw [intervalIntegral.integral_congr_ae hcongr, hy_sr.integral_deriv_eq_sub]
  let u : ℝ → ℝ := fun r ↦ e r - y r
  have hu_cont : ContinuousOn u (Icc a b) := he.sub hy_cont
  have hu_a : u a = 0 := by simp [u, y, B, G]
  have hβe_int : IntegrableOn (fun τ ↦ β τ * e τ + α τ) (Icc a b) :=
    (integrableOn_mul_continuousOn_Icc hβ he).add hα
  have hβy_int : IntegrableOn (fun τ ↦ β τ * y τ + α τ) (Icc a b) :=
    (integrableOn_mul_continuousOn_Icc hβ hy_cont).add hα
  have hu_inc : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≤ r → u r - u s ≤ ∫ τ in s..r, β τ * u τ := by
    intro s hs r hr hsr
    have hdiff_u : u r - u s = (e r - e s) - (y r - y s) := by dsimp [u]; ring
    rw [hdiff_u]
    refine (sub_le_sub (hinc s hs r hr hsr) (hy_inc s hs r hr hsr).ge).trans_eq ?_
    rw [← intervalIntegral.integral_sub (intervalIntegrable_of_integrableOn_uIcc hβe_int hs hr)
      (intervalIntegrable_of_integrableOn_uIcc hβy_int hs hr)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp [u]; ring
  suffices hu_t₀ : u t₀ ≤ 0 by rw [← hy_rhs]; exact sub_nonpos.mp hu_t₀
  by_contra h_pos; replace h_pos : 0 < u t₀ := not_le.mp h_pos
  let Z : Set ℝ := Icc a t₀ ∩ u ⁻¹' Iic 0
  have hZ_closed : IsClosed Z :=
    (hu_cont.mono (Icc_subset_Icc_right ht₀.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hZ_ne : Z.Nonempty := ⟨a, ⟨le_rfl, ht₀.1⟩, by rw [mem_preimage, mem_Iic, hu_a]⟩
  have hZ_bdd : BddAbove Z := ⟨t₀, fun s hs ↦ hs.1.2⟩
  let sStar : ℝ := sSup Z
  have hsStar_mem : sStar ∈ Z := hZ_closed.closure_eq ▸ csSup_mem_closure hZ_ne hZ_bdd
  have hsStar_Icc : sStar ∈ Icc a t₀ := hsStar_mem.1
  have hu_sStar_le : u sStar ≤ 0 := hsStar_mem.2
  have hu_pos_after : ∀ τ ∈ Ioc sStar t₀, 0 < u τ := fun τ hτ ↦ by
    by_contra hle
    exact not_le_of_gt hτ.1 (le_csSup hZ_bdd ⟨⟨hsStar_Icc.1.trans hτ.1.le, hτ.2⟩, not_lt.mp hle⟩)
  have hsub_st : Icc sStar t₀ ⊆ Icc a b := Icc_subset_Icc hsStar_Icc.1 ht₀.2
  have hβu_abs := integrableOn_mul_continuousOn_Icc (hβ.mono_set hsub_st).abs (hu_cont.mono hsub_st)
  have hβu_sgn := integrableOn_mul_continuousOn_Icc (hβ.mono_set hsub_st) (hu_cont.mono hsub_st)
  have hgron_hyp : ∀ r ∈ Icc sStar t₀, u r ≤ 0 + ∫ τ in sStar..r, |β τ| * u τ := by
    intro r hr
    have hmono : (∫ τ in sStar..r, β τ * u τ) ≤ ∫ τ in sStar..r, |β τ| * u τ := by
      refine intervalIntegral.integral_mono_ae_restrict hr.1
        (intervalIntegrable_of_integrableOn_uIcc hβu_sgn ⟨le_rfl, hsStar_Icc.2⟩ hr)
        (intervalIntegrable_of_integrableOn_uIcc hβu_abs ⟨le_rfl, hsStar_Icc.2⟩ hr) ?_
      rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (hu_pos_after τ ⟨hτ.1, hτ.2.trans hr.2⟩).le
    have hstep :=
      (hu_inc sStar (hsub_st ⟨le_rfl, hsStar_Icc.2⟩) r (hsub_st hr) hr.1).trans hmono
    linarith
  have hle_zero := le_mul_exp_integral_of_le_add_integral_mul_l1
    (hu_cont.mono hsub_st) (hβ.mono_set hsub_st).abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hgron_hyp t₀ ⟨hsStar_Icc.2, le_rfl⟩
  rw [zero_mul] at hle_zero; linarith

/-- **Interior right-differentiable signed $L^1$ Grönwall comparison** without absolute continuity
of `e` or integrability of `e'`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "le_add_integral_exp_of_hasDerivWithinAt_right_le"]
theorem le_add_integral_exp_of_hasDerivWithinAt_right_le {e' : ℝ → ℝ}
    (he : ContinuousOn e (Icc a b)) (he' : ∀ t ∈ Ioo a b, HasDerivWithinAt e (e' t) (Ioi t) t)
    (hα : IntegrableOn α (Icc a b)) (hβ : IntegrableOn β (Icc a b))
    (hle : ∀ t ∈ Ioo a b, e' t ≤ β t * e t + α t) :
    ∀ t ∈ Icc a b,
      e t ≤ e a * Real.exp (∫ τ in a..t, β τ) + ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) := by
  have hφ := (integrableOn_mul_continuousOn_Icc hβ he).add hα
  refine le_add_integral_exp_of_sub_le_integral_l1 he hα hβ fun s hs t ht hst ↦ ?_
  exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst
    (he.mono (Icc_subset_Icc hs.1 ht.2)) (fun τ hτ ↦ he' τ (Ioo_subset_Ioo hs.1 ht.2 hτ))
    (hφ.mono_set (Icc_subset_Icc hs.1 ht.2)) (fun τ hτ ↦ hle τ (Ioo_subset_Ioo hs.1 ht.2 hτ))

/-- `HasDerivWithinAt ... (Ici t)` variant of `le_add_integral_exp_of_hasDerivWithinAt_right_le`. -/
theorem le_add_integral_exp_of_hasDerivWithinAt_Ici_le {e' : ℝ → ℝ}
    (he : ContinuousOn e (Icc a b)) (he' : ∀ t ∈ Ioo a b, HasDerivWithinAt e (e' t) (Ici t) t)
    (hα : IntegrableOn α (Icc a b)) (hβ : IntegrableOn β (Icc a b))
    (hle : ∀ t ∈ Ioo a b, e' t ≤ β t * e t + α t) :
    ∀ t ∈ Icc a b,
      e t ≤ e a * Real.exp (∫ τ in a..t, β τ) + ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) :=
  le_add_integral_exp_of_hasDerivWithinAt_right_le he
    (fun t ht ↦ (he' t ht).mono Ioi_subset_Ici_self) hα hβ hle

/-- Interior `DifferentiableAt` specialization of signed $L^1$ Grönwall comparison on `(a, b)`. -/
theorem le_add_integral_exp_of_differentiableAt_Ioo_le (he : ContinuousOn e (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ e t) (hα : IntegrableOn α (Icc a b))
    (hβ : IntegrableOn β (Icc a b)) (hle : ∀ t ∈ Ioo a b, deriv e t ≤ β t * e t + α t) :
    ∀ t ∈ Icc a b,
      e t ≤ e a * Real.exp (∫ τ in a..t, β τ) + ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) :=
  le_add_integral_exp_of_hasDerivWithinAt_right_le he
    (fun t ht ↦ (hd t ht).hasDerivAt.hasDerivWithinAt) hα hβ hle

/-- Closed-interval `DifferentiableOn` specialization of signed $L^1$ Grönwall comparison. -/
theorem le_add_integral_exp_of_differentiableOn_Icc (he : DifferentiableOn ℝ e (Icc a b))
    (hα : IntegrableOn α (Icc a b)) (hβ : IntegrableOn β (Icc a b))
    (hle : ∀ t ∈ Ioo a b, deriv e t ≤ β t * e t + α t) :
    ∀ t ∈ Icc a b,
      e t ≤ e a * Real.exp (∫ τ in a..t, β τ) + ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) :=
  le_add_integral_exp_of_differentiableAt_Ioo_le he.continuousOn
    (fun t ht ↦ (he t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)) hα hβ hle

/-- **Carathéodory / absolutely continuous signed $L^1$ Grönwall comparison** on `[a, b]`. -/
theorem le_add_integral_exp_of_absolutelyContinuousOnInterval_ae_deriv_le
    (he : AbsolutelyContinuousOnInterval e a b) (hα : IntegrableOn α (Icc a b))
    (hβ : IntegrableOn β (Icc a b))
    (hle : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv e t ≤ β t * e t + α t) :
    ∀ t ∈ Icc a b,
      e t ≤ e a * Real.exp (∫ τ in a..t, β τ) + ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) := by
  intro t₀ ht₀
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have he_cont : ContinuousOn e (Icc a b) := uIcc_of_le hab ▸ he.continuousOn
  have hφ := (integrableOn_mul_continuousOn_Icc hβ he_cont).add hα
  have hle_Icc : ∀ᵐ τ ∂volume.restrict (Icc a b), deriv e τ ≤ β τ * e τ + α τ := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  refine le_add_integral_exp_of_sub_le_integral_l1 he_cont hα hβ (fun s hs t ht hst ↦ ?_) t₀ ht₀
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have he_st := he.mono (by rw [uIcc_of_le hst, uIcc_of_le hab]; exact hsub)
  rw [← he_st.integral_deriv_eq_sub]
  exact intervalIntegral.integral_mono_ae_restrict hst he_st.intervalIntegrable_deriv
    (intervalIntegrable_of_integrableOn_uIcc hφ hs ht)
    (ae_mono (Measure.restrict_mono hsub le_rfl) hle_Icc)

/-- Explicit `HasDerivAt` companion to
`ODE.le_add_integral_exp_of_absolutelyContinuousOnInterval_ae_deriv_le` on `Icc a b`.
See [paperlib2026ad]. -/
@[main_result, cite paperlib2026ad "le_add_integral_exp_of_ae_hasDerivAt_le"]
theorem le_add_integral_exp_of_ae_hasDerivAt_le {e' : ℝ → ℝ}
    (he : AbsolutelyContinuousOnInterval e a b) (hα : IntegrableOn α (Icc a b))
    (hβ : IntegrableOn β (Icc a b)) (he' : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt e (e' t) t)
    (hle : ∀ᵐ t ∂volume.restrict (Icc a b), e' t ≤ β t * e t + α t) :
    ∀ t ∈ Icc a b,
      e t ≤ e a * Real.exp (∫ τ in a..t, β τ) + ∫ s in a..t, α s * Real.exp (∫ τ in s..t, β τ) := by
  refine le_add_integral_exp_of_absolutelyContinuousOnInterval_ae_deriv_le he hα hβ ?_
  rw [restrict_Ioo_eq_restrict_Icc]
  filter_upwards [he', hle] with t htd ht_le using htd.deriv ▸ ht_le

end SignedL1Gronwall

/-! ### Non-vacuity witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- Concrete bounded Carathéodory vector field `f(t, x) = 1_{[1/2, 1]}(t) · √(min |x| 1)` on `ℝ`.
See [paperlib2026ad]. -/
@[expose, cite paperlib2026ad "peanoCaratheodoryField"]
noncomputable def peanoCaratheodoryField (t x : ℝ) : ℝ :=
  (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * Real.sqrt (min |x| 1)

/-- Definitional unfolding of `ODE.peanoCaratheodoryField`. -/
theorem peanoCaratheodoryField_def (t x : ℝ) :
    peanoCaratheodoryField t x =
      (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * Real.sqrt (min |x| 1) := rfl

@[simp, grind =]
theorem peanoCaratheodoryField_apply (t x : ℝ) :
    peanoCaratheodoryField t x =
      (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * Real.sqrt (min |x| 1) := rfl

/-- **Positive bounded-Carathéodory witness** on `[0, 1]` with majorant `1_{[1/2, 1]}`. -/
theorem isCaratheodoryBoundedOn_peanoCaratheodoryField :
    IsCaratheodoryBoundedOn peanoCaratheodoryField 0 1
      ((Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) := by
  let m : ℝ → ℝ := (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hm_meas : Measurable m := measurable_const.indicator measurableSet_Icc
  have hm_int : IntegrableOn m (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
  have hm_nn : ∀ t : ℝ, 0 ≤ m t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  refine ⟨by norm_num, hm_int, fun _ ↦ (hm_meas.mul measurable_const).aestronglyMeasurable,
    Eventually.of_forall fun _ ↦ continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_abs.min continuous_const)),
    Eventually.of_forall fun t x ↦ ?_⟩
  rw [peanoCaratheodoryField_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm_nn t),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (hm_nn t)
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (min_le_right |x| 1))

/-- **Time-discontinuity witness**: `t ↦ peanoCaratheodoryField t 1` is not continuous on `[0, 1]`.
-/
theorem not_continuousOn_peanoCaratheodoryField_time :
    ¬ ContinuousOn (fun t ↦ peanoCaratheodoryField t 1) (Icc 0 1) := by
  intro hcont
  let s : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 3)
  have hs_mem (n : ℕ) : s n ∈ Icc (0 : ℝ) 1 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hle : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [one_div_nonneg.mpr hpos.le]⟩
  have hs_tend : Tendsto s atTop (𝓝 (1 / 2 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
  have hs_val (n : ℕ) : peanoCaratheodoryField (s n) 1 = 0 := by
    have hnot : s n ∉ Icc (1 / 2 : ℝ) 1 :=
      fun hm ↦ not_le_of_gt (sub_lt_self _ (by positivity)) hm.1
    rw [peanoCaratheodoryField_apply, Set.indicator_of_notMem hnot, zero_mul]
  have hhalf_val : peanoCaratheodoryField (1 / 2) 1 = 1 := by
    rw [peanoCaratheodoryField_apply, Set.indicator_of_mem (by norm_num)]; norm_num
  have htend_val := (hcont (1 / 2) (by norm_num)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
      (Eventually.of_forall hs_mem))
  simp only [Function.comp_def, hs_val, hhalf_val] at htend_val
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend_val)

/-- **Spatial non-Lipschitz witness**: `ODE.peanoCaratheodoryField` fails
`ODE.IsCaratheodoryLipschitzOn` on `[0, 1]` for every weight `k : ℝ → ℝ`. -/
theorem not_isCaratheodoryLipschitzOn_peanoCaratheodoryField (k : ℝ → ℝ) :
    ¬ IsCaratheodoryLipschitzOn peanoCaratheodoryField 0 1 k := by
  intro hf
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  have : NeZero (volume.restrict (Icc (1 / 2 : ℝ) 1)) := neZero_volume_restrict_Icc (by norm_num)
  obtain ⟨t, ht_mem, htlip⟩ := ((ae_restrict_mem measurableSet_Icc).and
    (ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_lipschitz)).exists
  let M : ℝ := |k t| + 2
  have hM_pos : 0 < M := by positivity
  have hM_sq_ge : 1 ≤ M ^ 2 := by
    have : (2 : ℝ) ≤ M := by dsimp [M]; linarith [abs_nonneg (k t)]
    nlinarith
  let x : ℝ := 1 / M ^ 2
  have hx_nonneg : 0 ≤ x := by positivity
  have hspec := htlip x 0
  have hfx : peanoCaratheodoryField t x = 1 / M := by
    rw [peanoCaratheodoryField_apply, Set.indicator_of_mem ht_mem, one_mul,
      abs_of_nonneg hx_nonneg, min_eq_left (div_le_one_of_le₀ hM_sq_ge (by positivity)),
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hM_pos.le]
  have hf0 : peanoCaratheodoryField t 0 = 0 := by simp [peanoCaratheodoryField_apply]
  rw [hfx, hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / M), abs_of_nonneg hx_nonneg] at hspec
  have hmul := mul_le_mul_of_nonneg_right
    (hspec.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx_nonneg)) (sq_nonneg M)
  have h1 : 1 / M * M ^ 2 = M := by field_simp [hM_pos.ne']
  have h2 : |k t| * (1 / M ^ 2) * M ^ 2 = |k t| := by field_simp [hM_pos.ne']
  rw [h1, h2] at hmul; dsimp [M] at hmul; linarith

/-- **Active Carathéodory–Peano existence witness** for `ODE.peanoCaratheodoryField` on `[0, 1]`. -/
theorem exists_solution_peanoCaratheodoryField (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, AbsolutelyContinuousOnInterval x 0 1 ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 1, x t = x₀ + ∫ s in 0..t, peanoCaratheodoryField s (x s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1), HasDerivAt x (peanoCaratheodoryField t (x t)) t) := by
  obtain ⟨x, -, hx_ac, hx0, -, hx_sol, hx_deriv, -⟩ :=
    isCaratheodoryBoundedOn_peanoCaratheodoryField.exists_solution x₀
  exact ⟨x, hx_ac, hx0, hx_sol, hx_deriv⟩

/-- On any real normed space `E`, `(t, x) ↦ x` is $L^1$-Carathéodory-Lipschitz on `[0, 1]`. -/
theorem isCaratheodoryLipschitzOn_id (E : Type*) [NormedAddCommGroup E] :
    IsCaratheodoryLipschitzOn (fun _ (x : E) ↦ x) 0 1 (fun _ ↦ 1) := by
  rw [isCaratheodoryLipschitzOn_iff]
  exact ⟨by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ zero_le_one, fun _ ↦ aestronglyMeasurable_const,
    integrableOn_zero, Eventually.of_forall fun _ x y ↦ by rw [one_mul]⟩

/-- **Negative `[Nontrivial E]` witness**: `(t, x) ↦ x` fails `ODE.IsCaratheodoryBoundedOn` on
`[0, 1]` for every `m : ℝ → ℝ`. -/
theorem not_isCaratheodoryBoundedOn_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (m : ℝ → ℝ) : ¬ IsCaratheodoryBoundedOn (fun _ (x : E) ↦ x) 0 1 m := by
  intro hf
  have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := neZero_volume_restrict_Icc zero_lt_one
  obtain ⟨t, ht⟩ := hf.ae_norm_le.exists
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hspec := ht (((|m t| + 1) / ‖v‖) • v)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hv_pos.le),
    div_mul_cancel₀ _ hv_pos.ne'] at hspec
  linarith [le_abs_self (m t)]

/-- **Sharpness witness 1 (necessity of `ContinuousOn e (Icc a b)`)**: `e = 1_{(0, ∞)}` on `[0, 1]`
with `α = 0, β = 0` is integrable on `[0, 1]` and differentiable on `(0, 1)` with `deriv e t = 0`,
yet violates the Grönwall comparison bound at `t = 1`. -/
theorem gronwall_counterexample_indicator_Ioi :
    let e : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    IntegrableOn e (Icc 0 1) ∧ e 0 = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ e t ∧ deriv e t ≤ 0 * e t + 0) ∧
      ¬ (e 1 ≤ e 0 * Real.exp (∫ _ in (0 : ℝ)..1, (0 : ℝ)) +
          ∫ s in (0 : ℝ)..1, (0 : ℝ) * Real.exp (∫ _ in s..1, (0 : ℝ))) := by
  dsimp only
  let e : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have he0 : e 0 = 0 := Set.indicator_of_notMem (notMem_Ioi.mpr le_rfl) _
  have he1 : e 1 = 1 := Set.indicator_of_mem (by norm_num) _
  refine ⟨(integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioi,
    he0, fun t ht ↦ ?_, ?_⟩
  · have hd : HasDerivAt e 0 t := by
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht.1] with _ hs using Set.indicator_of_mem hs _
    exact ⟨hd.differentiableAt, by rw [hd.deriv]; norm_num⟩
  · change ¬ (e 1 ≤ e 0 * Real.exp (∫ _ in (0 : ℝ)..1, (0 : ℝ)) +
      ∫ s in (0 : ℝ)..1, (0 : ℝ) * Real.exp (∫ _ in s..1, (0 : ℝ)))
    rw [he0, he1]; simp

end Witnesses

end ODE
