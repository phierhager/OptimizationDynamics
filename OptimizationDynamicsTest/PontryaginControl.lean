/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Variations
import OptimizationDynamics.OptimalControl.Pontryagin
import Mathlib.Tactic.NormNum

/-!
# Pontryagin Maximum Principle and Sufficient Optimality Tests (`13.14–13.17`)

Concrete non-vacuity and non-tautology witnesses for:
- `existsUnique_adjoint_costate`, `hasFDerivAt_controlToState`, `adjoint_gradient_representation`,
  and `needle_variation_tendsto` (`Variations.lean`)
- `pontryagin_maximum_principle_at`, `pontryagin_maximum_principle_ae`,
  `mangasarian_sufficient_optimality`, and `arrow_sufficient_optimality` (`Pontryagin.lean`)
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamicsTest.PontryaginControl

/-- Concrete controlled integrator `x' = u` on `[0, 1]` with control bounds `[-2, 2]`. -/
private def boundedIntegrator : ControlledCaratheodorySystem ℝ ℝ :=
  ControlledCaratheodorySystem.ofCaratheodory
    (fun _ _ u ↦ u) 0 1 (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ Icc (-2) 2) zero_le_one
    integrableOn_zero (Eventually.of_forall fun _ ↦ le_rfl)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ continuous_id)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ _ hu₀ ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact hu₀)
    (Eventually.of_forall fun _ _ _ _ _ ↦ by simp)

@[simp] private theorem boundedIntegrator_a : boundedIntegrator.a = 0 := rfl
@[simp] private theorem boundedIntegrator_b : boundedIntegrator.b = 1 := rfl
@[simp] private theorem boundedIntegrator_f (t x u : ℝ) : boundedIntegrator.f t x u = u := rfl

private theorem adm_neg_one :
    IsOpenLoopAdmissible boundedIntegrator.admissible 0 1 (fun _ ↦ (-1 : ℝ)) :=
  ⟨measurable_const,
    ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩

private theorem costate_neg_one :
    IsAdjointCostate (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun _ ↦ (0 : ℝ)) (-1 : ℝ) 0 1
      (fun _ ↦ (-1 : ℝ)) :=
  ⟨continuousOn_const, fun t _ ↦ by simp⟩

private theorem hasFDerivAt_id_one (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ x) (innerSL ℝ (1 : ℝ)) z := by
  have h_eq : ContinuousLinearMap.id ℝ ℝ = innerSL ℝ (1 : ℝ) :=
    ContinuousLinearMap.ext fun x ↦ by
      rw [ContinuousLinearMap.id_apply, innerSL_apply_apply, Real.inner_apply, one_mul]
  rw [← h_eq]
  exact hasFDerivAt_id z

/-- Unique backward adjoint costate witness via `existsUnique_adjoint_costate`. -/
example : ∃ p : ℝ → ℝ, IsAdjointCostate (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun _ ↦ (0 : ℝ)) (-1) 0 1 p ∧
    EqOn p (fun _ ↦ (-1 : ℝ)) (Icc 0 1) := by
  obtain ⟨p, hp, _, _, hp_uniq⟩ := existsUnique_adjoint_costate (H := ℝ) zero_le_one
    aestronglyMeasurable_const (by simp)
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1)) (-1 : ℝ)
  exact ⟨p, hp, fun t ht ↦ (hp_uniq _ costate_neg_one ht).symm⟩

/-- Differentiability witness for the control-to-state map `u ↦ x` of `x' = u`. -/
example :
    ∃ stateOp : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ),
      (∀ u₀ : C(Icc (0 : ℝ) 1, ℝ), ∃ L_lin : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ),
        HasFDerivAt stateOp L_lin u₀) := by
  obtain ⟨stateOp, _, hdiff⟩ := hasFDerivAt_controlToState (E := ℝ) (V := ℝ)
    (fun _ _ u ↦ u) (fun _ _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ) zero_le_one (0 : ℝ)
    (M := 1) zero_le_one continuous_snd
    (fun _ _ _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    continuous_const (fun _ _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
      by simpa using norm_snd_le z)
  exact ⟨stateOp, fun u₀ ↦ let ⟨L_lin, hL, _⟩ := hdiff u₀; ⟨L_lin, hL⟩⟩

/-- Adjoint gradient representation witness for `A = 0, B = id, gradL = 0, gradΦ = 1, p ≡ -1`. -/
example (h : C(Icc (0 : ℝ) 1, ℝ)) :
    ⟪(1 : ℝ), ∫ s in (0 : ℝ)..1, h (projIcc 0 1 zero_le_one s)⟫_ℝ +
        ∫ t in (0 : ℝ)..1, (⟪(0 : ℝ), ∫ s in (0 : ℝ)..t, h (projIcc 0 1 zero_le_one s)⟫_ℝ +
          ((-1 : ℝ →L[ℝ] ℝ) (h (projIcc 0 1 zero_le_one t)))) =
      ∫ t in (0 : ℝ)..1, ((-1 : ℝ →L[ℝ] ℝ) (h (projIcc 0 1 zero_le_one t)) -
        ⟪(-1 : ℝ), h (projIcc 0 1 zero_le_one t)⟫_ℝ) := by
  let h_ext : ℝ → ℝ := fun s ↦ h (projIcc 0 1 zero_le_one s)
  have hh_cont : Continuous h_ext := h.continuous.comp continuous_projIcc
  let δx : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, h_ext s
  have hδx_cont : ContinuousOn δx (Icc 0 1) := by
    have hii : IntegrableOn h_ext (uIcc 0 1) := hh_cont.continuousOn.integrableOn_uIcc
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval hii
  exact adjoint_gradient_representation (H := ℝ) (V := ℝ)
    (A := fun _ ↦ 0) (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (gradL := fun _ ↦ 0) (gradLu := fun _ ↦ (-1 : ℝ →L[ℝ] ℝ))
    zero_le_one (1 : ℝ) aestronglyMeasurable_const
    (by simp) integrableOn_zero
    costate_neg_one h_ext hh_cont.continuousOn.integrableOn_Icc
    (hh_cont.neg.continuousOn.integrableOn_Icc) δx hδx_cont
    (fun t _ ↦ by simp [δx, h_ext])

/-- Needle variation limit witness jumping from `u ≡ -1` to `v = 0` at `t₀ = 1/2`. -/
example :
    TendstoUniformlyOn
      (fun ε t ↦ if hε : 0 < ε ∧ ε < (1 / 4 : ℝ) then
        ε⁻¹ • (boundedIntegrator.state (0 : ℝ) (needle_admissible_of_lt boundedIntegrator
          adm_neg_one (t₀ := (1 / 2 : ℝ)) (r := (1 / 4 : ℝ)) (v := (0 : ℝ))
          (by norm_num) (by norm_num) hε.2 (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)) t -
          boundedIntegrator.state (0 : ℝ) adm_neg_one t)
        else 0)
      (fun _ ↦ (1 : ℝ)) (𝓝[>] 0) (Icc (1 / 2 : ℝ) 1) := by
  refine needle_variation_tendsto boundedIntegrator (0 : ℝ) adm_neg_one
    (t₀ := (1 / 2 : ℝ)) (r := (1 / 4 : ℝ)) (v := (0 : ℝ)) (A := fun _ ↦ (0 : ℝ →L[ℝ] ℝ))
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
    aestronglyMeasurable_const (by simp)
    (fun η hη ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ y _ ↦ by
      simp only [boundedIntegrator_f, zero_apply, sub_self, norm_zero]
      exact mul_nonneg hη.le (norm_nonneg _)⟩)
    (δx₀ := 1) ?_ ?_ continuousOn_const (fun _ _ ↦ by simp)
  · have hlim : Tendsto (fun ε : ℝ ↦ ε⁻¹ • ∫ _ in ((1 / 2 : ℝ) - ε)..(1 / 2 : ℝ), (1 : ℝ))
        (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [sub_sub_cancel, smul_eq_mul, inv_mul_cancel₀ hε.ne']
    exact hlim.congr (fun ε ↦ by simp)
  · refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp

private theorem lq_quad_concave :
    ConcaveOn ℝ (univ ×ˢ Icc (-2 : ℝ) 2)
      (fun q : ℝ × ℝ ↦ pontryaginHamiltonian boundedIntegrator.f
        (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) 0 q.1 q.2 (-1 : ℝ)) := by
  refine ⟨convex_univ.prod (convex_Icc (-2) 2), fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  simp only [pontryaginHamiltonian, boundedIntegrator_f, Real.inner_apply, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hq₁ hq₂ ⊢
  have hsq : a * q₁.2 ^ 2 + b * q₂.2 ^ 2 - (a * q₁.2 + b * q₂.2) ^ 2 =
      a * b * (q₁.2 - q₂.2) ^ 2 := by
    calc a * q₁.2 ^ 2 + b * q₂.2 ^ 2 - (a * q₁.2 + b * q₂.2) ^ 2
      _ = (a + b) * (a * q₁.2 ^ 2 + b * q₂.2 ^ 2) - (a * q₁.2 + b * q₂.2) ^ 2 := by
          rw [hab, one_mul]
      _ = a * b * (q₁.2 - q₂.2) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (q₁.2 - q₂.2) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private theorem lq_optimal_by_mangasarian :
    ∀ {w : ℝ → ℝ} (hw : IsOpenLoopAdmissible boundedIntegrator.admissible 0 1 w),
      bolzaCost (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) (fun x ↦ x) 0 1
          (boundedIntegrator.state (0 : ℝ) adm_neg_one) (fun _ ↦ -1) ≤
        bolzaCost (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) (fun x ↦ x) 0 1
          (boundedIntegrator.state (0 : ℝ) hw) w := by
  intro w hw
  have hLw_int : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (w s) ^ 2) (Icc 0 1) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (2 : ℝ))).mono'
      (measurable_const.mul (hw.1.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hw.2] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hs.1, hs.2]
  refine mangasarian_sufficient_optimality boundedIntegrator (0 : ℝ)
    (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) (fun x ↦ x) univ (Icc (-2 : ℝ) 2) (convex_Icc (-2) 2)
    adm_neg_one (fun _ _ ↦ mem_univ _)
    (Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (1 : ℝ) (convexOn_id convex_univ)
    (hasFDerivAt_id_one (boundedIntegrator.state 0 adm_neg_one 1))
    aestronglyMeasurable_const (by simp) integrableOn_zero costate_neg_one
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ lq_quad_concave)
    (Eventually.of_forall fun t ↦ ⟨0, ?_, ContinuousLinearMap.ext fun x ↦ by simp⟩)
    (Eventually.of_forall fun _ v _ ↦ by
      simp only [pontryaginHamiltonian, boundedIntegrator_f, Real.inner_apply]
      nlinarith [sq_nonneg (v + 1)])
    hw (fun _ _ ↦ mem_univ _) hw.2 hLw_int
  have hfn : (fun q : ℝ × ℝ ↦
      pontryaginHamiltonian boundedIntegrator.f (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) t q.1 q.2 (-1)) =
      fun q : ℝ × ℝ ↦ -q.2 - (1 / 2 : ℝ) * q.2 ^ 2 := by
    ext ⟨x, u⟩; simp [pontryaginHamiltonian]
  rw [hfn]
  have hd : HasDerivAt (fun u : ℝ ↦ -u - (1 / 2 : ℝ) * u ^ 2) 0 (-1 : ℝ) := by
    have h1 :=
      ((hasDerivAt_id' (-1 : ℝ)).neg).sub ((hasDerivAt_pow 2 (-1 : ℝ)).const_mul (1 / 2 : ℝ))
    exact h1.congr_deriv (by norm_num)
  exact (hd.hasFDerivAt.comp (boundedIntegrator.state 0 adm_neg_one t, (-1 : ℝ))
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv (g' := (0 : (ℝ × ℝ) →L[ℝ] ℝ))
    (by simp)

/-- Arrow sufficiency witness on the same bounded linear-quadratic problem (nonconvexity-free). -/
example {w : ℝ → ℝ} (hw : IsOpenLoopAdmissible boundedIntegrator.admissible 0 1 w) :
    bolzaCost (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) (fun x ↦ x) 0 1
        (boundedIntegrator.state (0 : ℝ) adm_neg_one) (fun _ ↦ -1) ≤
      bolzaCost (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) (fun x ↦ x) 0 1
        (boundedIntegrator.state (0 : ℝ) hw) w := by
  have hLw_int : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (w s) ^ 2) (Icc 0 1) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (2 : ℝ))).mono'
      (measurable_const.mul (hw.1.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hw.2] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hs.1, hs.2]
  refine arrow_sufficient_optimality boundedIntegrator (0 : ℝ)
    (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) (fun x ↦ x) univ (Icc (-2 : ℝ) 2)
    adm_neg_one (mem_univ _)
    (Eventually.of_forall fun _ ↦ by simp)
    (Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (1 : ℝ) (convexOn_id convex_univ)
    (hasFDerivAt_id_one (boundedIntegrator.state 0 adm_neg_one 1))
    aestronglyMeasurable_const (by simp) integrableOn_zero costate_neg_one
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun t x _ ↦ ⟨1 / 2, by
      rintro _ ⟨v, _, rfl⟩
      simp only [pontryaginHamiltonian, boundedIntegrator_f, Real.inner_apply]
      nlinarith [sq_nonneg (v + 1)]⟩)
    (Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun _ v _ ↦ by
      simp only [pontryaginHamiltonian, boundedIntegrator_f, Real.inner_apply]
      nlinarith [sq_nonneg (v + 1)])
    hw (fun _ _ ↦ mem_univ _) hw.2 hLw_int
  · have hconst : (fun x : ℝ ↦
        maximizedHamiltonian boundedIntegrator.f (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2)
          (Icc (-2 : ℝ) 2) t x (-1)) = fun _ ↦ (1 / 2 : ℝ) := by
      ext x
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨1 / 2, ⟨-1, ⟨by norm_num, by norm_num⟩, by
          simp [pontryaginHamiltonian]; norm_num⟩⟩ ?_
        rintro _ ⟨v, _, rfl⟩
        simp only [pontryaginHamiltonian, boundedIntegrator_f, Real.inner_apply]
        nlinarith [sq_nonneg (v + 1)]
      · exact le_csSup ⟨1 / 2, by
          rintro _ ⟨v, _, rfl⟩
          simp only [pontryaginHamiltonian, boundedIntegrator_f, Real.inner_apply]
          nlinarith [sq_nonneg (v + 1)]⟩ ⟨-1, ⟨by norm_num, by norm_num⟩, by
          simp [pontryaginHamiltonian]; norm_num⟩
    rw [hconst]
    exact concaveOn_const (1 / 2 : ℝ) convex_univ
  · have hconst : (fun x : ℝ ↦
        pontryaginHamiltonian boundedIntegrator.f (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2)
          t x (-1 : ℝ) (-1 : ℝ)) = fun _ ↦ (1 / 2 : ℝ) := by
      ext x; simp [pontryaginHamiltonian]; norm_num
    rw [hconst]
    convert hasFDerivAt_const (1 / 2 : ℝ) (boundedIntegrator.state 0 adm_neg_one t)
    exact ContinuousLinearMap.ext fun a ↦ by simp

/-- Pontryagin Maximum Principle witness on `u* ≡ -1` maximizing `H` a.e. over `[-2, 2]`. -/
example :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ v ∈ Icc (-2 : ℝ) 2,
      pontryaginHamiltonian boundedIntegrator.f (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2)
          t (boundedIntegrator.state (0 : ℝ) adm_neg_one t) v (-1 : ℝ) ≤
        pontryaginHamiltonian boundedIntegrator.f (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2)
          t (boundedIntegrator.state (0 : ℝ) adm_neg_one t) (-1 : ℝ) (-1 : ℝ) :=
  pontryagin_maximum_principle_ae boundedIntegrator (0 : ℝ)
    (fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2) (fun x ↦ x) (Icc (-2 : ℝ) 2)
    (fun v hv _ _ ↦ hv) adm_neg_one lq_optimal_by_mangasarian (1 : ℝ)
    (hasFDerivAt_id_one (boundedIntegrator.state 0 adm_neg_one 1))
    aestronglyMeasurable_const (by simp)
    (fun η hη ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ y _ ↦ by
      simp only [boundedIntegrator_f, zero_apply, sub_self, norm_zero]
      exact mul_nonneg hη.le (norm_nonneg _)⟩)
    (gradL := fun _ ↦ (0 : ℝ))
    (by simp)
    (fun η hη ↦ ⟨1, zero_lt_one, Eventually.of_forall fun s (y : ℝ) _ ↦ by
      simp only [sub_self, inner_zero_left, abs_zero]
      exact mul_nonneg hη.le (norm_nonneg (y - boundedIntegrator.state 0 adm_neg_one s))⟩)
    (fun hy hw ↦ (measurable_const.mul (hw.1.pow_const 2)).aestronglyMeasurable)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun _ _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun v _ ↦ ⟨fun _ ↦ 0, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl,
      Eventually.of_forall fun _ _ ↦ by simp⟩)
    (Eventually.of_forall fun _ ↦ by
      change ContinuousOn (fun v : ℝ ↦ v) (Icc (-2) 2)
      exact continuous_id.continuousOn)
    (Eventually.of_forall fun _ ↦ (continuous_const.mul (continuous_id.pow 2)).continuousOn)
    costate_neg_one

#print axioms existsUnique_adjoint_costate
#print axioms hasFDerivAt_controlToState
#print axioms adjoint_gradient_representation
#print axioms needle_variation_tendsto
#print axioms pontryagin_maximum_principle_at
#print axioms pontryagin_maximum_principle_ae
#print axioms mangasarian_sufficient_optimality
#print axioms arrow_sufficient_optimality

end OptimizationDynamicsTest.PontryaginControl
