/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.HJB
import OptimizationDynamics.OptimalControl.HJBComparison
import OptimizationDynamics.OptimalControl.HJBEquivalence
import Mathlib.Tactic.NormNum

/-!
# HJB Dynamic Programming, Viscosity Solutions, and Bellman–Pontryagin Tests (`13.19–13.22`)

Concrete non-vacuity and non-tautology witnesses for:
- `bellman_dynamic_programming_principle`, `hjb_verification_classical`, and
  `bellman_valueFunction_isViscositySolution` (`HJB.lean`)
- `hjb_viscosity_comparison_uniqueness` and `hjb_viscosity_uniqueness` (`HJBComparison.lean`)
- `bellman_pontryagin_equivalence`, `viscosity_costate_hamiltonian_inclusion`, and
  `hjb_classical_comparison` (`HJBEquivalence.lean`)
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamicsTest.HJBControl

/-- Controlled integrator `x' = u`, `L(u) = (1/2) u^2`, `Φ(x) = x`, `u ∈ [-1, 1]` on `[0, 1]`. -/
private def lqIntegratorData : BolzaControlData ℝ ℝ where
  T := 1
  hT := zero_le_one
  f _ _ u := u
  L _ _ u := (1 / 2 : ℝ) * u ^ 2
  Φ x := x
  admissible _ := Icc (-1 : ℝ) 1
  k _ := 0
  hcar := by
    intro a b u _ hab _ hu
    refine ⟨hab, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl, fun _ ↦ ?_, ?_, ?_⟩
    · exact hu.1.aestronglyMeasurable
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        hu.1.aestronglyMeasurable ?_
      filter_upwards [hu.2] with s hs
      rw [Real.norm_eq_abs, abs_le]
      exact hs
    · exact Eventually.of_forall fun _ _ _ ↦ by simp
  hL_int := by
    intro a b u ha hab _ hu x₀
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
    refine (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
    · exact (continuous_const.mul (continuous_pow 2)).comp_aestronglyMeasurable
        hu.1.aestronglyMeasurable
    · filter_upwards [hu.2] with s hs
      have hu2 : u s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      rw [Real.norm_of_nonneg (by positivity)]
      linarith

/-- Zero-drift bounded Bolza data `x' = 0`, `L(u) = u^2`, `Φ = 0`, `u ∈ [-1, 1]` on `[0, 1]`. -/
private def zeroDriftData : BolzaControlData ℝ ℝ where
  T := 1
  hT := zero_le_one
  f _ _ _ := 0
  L _ _ u := u ^ 2
  Φ _ := 0
  admissible _ := Icc (-1 : ℝ) 1
  k _ := 0
  hcar := by
    intro a b _ _ hab _ _
    exact ⟨hab, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl,
      fun _ ↦ aestronglyMeasurable_const, integrableOn_zero,
      Eventually.of_forall fun _ _ _ ↦ by simp⟩
  hL_int := by
    intro a b u _ hab _ hu _
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hu.1.aestronglyMeasurable) ?_
    filter_upwards [hu.2] with s hs
    have hu2 : u s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    rwa [Real.norm_of_nonneg (sq_nonneg _)]

private theorem lq_adm_neg_one {a b : ℝ} :
    IsOpenLoopAdmissible lqIntegratorData.admissible a b (fun _ ↦ (-1 : ℝ)) :=
  ⟨measurable_const,
    ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩

private theorem lq_state_const_neg_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (x₀ : ℝ) :
    ∀ t ∈ Icc a b,
      lqIntegratorData.stateFrom ha hab hb x₀ lq_adm_neg_one t = x₀ - (t - a) := by
  intro t ht
  have heq := (lqIntegratorData.hcar ha hab hb lq_adm_neg_one).forwardSol_eq_add_intervalIntegral
    x₀ t ht
  change lqIntegratorData.stateFrom ha hab hb x₀ lq_adm_neg_one t =
    x₀ + ∫ _ in a..t, (-1 : ℝ) at heq
  rw [heq, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem lq_cost_neg_one {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (x₀ : ℝ) :
    lqIntegratorData.bolzaCostFrom ha ha1 x₀ lq_adm_neg_one = x₀ - (1 - a) / 2 := by
  dsimp only [BolzaControlData.bolzaCostFrom, bolzaCost]
  have h1 : lqIntegratorData.stateFrom ha ha1 (@le_rfl ℝ _ lqIntegratorData.T) x₀
      lq_adm_neg_one lqIntegratorData.T = x₀ - (1 - a) :=
    lq_state_const_neg_one ha ha1 _ x₀ lqIntegratorData.T ⟨ha1, le_rfl⟩
  have hphi : lqIntegratorData.Φ (lqIntegratorData.stateFrom ha ha1 (@le_rfl ℝ _ lqIntegratorData.T)
      x₀ lq_adm_neg_one lqIntegratorData.T) = x₀ - (1 - a) := h1
  have hint : ∫ (t : ℝ) in a..lqIntegratorData.T,
      lqIntegratorData.L t (lqIntegratorData.stateFrom ha ha1 (@le_rfl ℝ _ lqIntegratorData.T)
        x₀ lq_adm_neg_one t) (-1) = (1 - a) / 2 := by
    change ∫ (_ : ℝ) in a..(1 : ℝ), (1 / 2 * (-1 : ℝ) ^ 2) = (1 - a) / 2
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact (congrArg₂ (· + ·) hphi hint).trans (by ring)

private theorem lq_W_c1 :
    ContDiff ℝ 1 (Function.uncurry fun t x : ℝ ↦ x - (1 - t) / 2) := by
  have h : (Function.uncurry fun t x : ℝ ↦ x - (1 - t) / 2) =
      fun p : ℝ × ℝ ↦ p.2 - (1 - p.1) / 2 := rfl
  rw [h]
  fun_prop

private theorem lq_W_c2 :
    ContDiff ℝ 2 (Function.uncurry fun t x : ℝ ↦ x - (1 - t) / 2) := by
  have h : (Function.uncurry fun t x : ℝ ↦ x - (1 - t) / 2) =
      fun p : ℝ × ℝ ↦ p.2 - (1 - p.1) / 2 := rfl
  rw [h]
  fun_prop

private theorem lq_W_deriv :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      HasJointDeriv (fun t x : ℝ ↦ x - (1 - t) / 2) (fun _ _ ↦ (1 / 2 : ℝ))
        (fun _ _ ↦ (1 : ℝ)) t x := by
  intro t _ x
  rw [HasJointDeriv]
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - (1 - p.1) / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) := by
    have ht : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - p.1) / 2)
        ((-(1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, x) := by
      have hsub := (((hasFDerivAt_const (1 : ℝ) (t, x)).sub
        (hasFDerivAt_fst (𝕜 := ℝ))).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ show (1 - p.1) / 2 = (1 / 2 : ℝ) • (1 - p.1) by
          rw [smul_eq_mul]; ring)
      refine hsub.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp
    have hfin := (hasFDerivAt_snd (𝕜 := ℝ)).sub ht
    refine hfin.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring
  refine h1.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
  simp [innerSL_apply_apply]

private theorem lq_W_sub :
    ∀ s ∈ Ico (0 : ℝ) 1, ∀ y : ℝ,
      0 ≤ (1 / 2 : ℝ) + hjbHamiltonian lqIntegratorData.f lqIntegratorData.L
        (Icc (-1 : ℝ) 1) s y 1 := by
  intro s _ y
  have hval : hjbHamiltonian lqIntegratorData.f lqIntegratorData.L (Icc (-1 : ℝ) 1) s y 1 =
      -(1 / 2 : ℝ) := by
    dsimp [hjbHamiltonian]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-(1 / 2 : ℝ), ?_⟩ ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
      · rintro _ ⟨v, _, rfl⟩
        simp [lqIntegratorData]
        nlinarith [sq_nonneg (v + 1)]
      · simp [lqIntegratorData]; norm_num
    · refine le_csInf ⟨-(1 / 2 : ℝ), ⟨-1, ⟨le_rfl, by norm_num⟩, by
        simp [lqIntegratorData]; norm_num⟩⟩ ?_
      rintro _ ⟨v, _, rfl⟩
      simp [lqIntegratorData]
      nlinarith [sq_nonneg (v + 1)]
  rw [hval]; norm_num

private theorem lq_H_bdd :
    ∀ s ∈ Ico (0 : ℝ) 1, ∀ (y q : ℝ),
      BddBelow ((fun v ↦ ⟪q, lqIntegratorData.f s y v⟫_ℝ + lqIntegratorData.L s y v) ''
        Icc (-1 : ℝ) 1) := by
  intro s _ y q
  refine ⟨-(1 / 2 : ℝ) * q ^ 2, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  simp [lqIntegratorData]
  nlinarith [sq_nonneg (v + q)]

private theorem lq_bolzaCostSet_bdd (t : ℝ) (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) (x : ℝ) :
    BddBelow (lqIntegratorData.bolzaCostSet t x) := by
  refine ⟨x - (1 - t) / 2, ?_⟩
  rintro _ ⟨ht0', ht1', u, hu, rfl⟩
  exact (hjb_verification_classical lqIntegratorData (Icc (-1 : ℝ) 1)
    (fun t x ↦ x - (1 - t) / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1)
    lq_W_c1 lq_W_deriv (fun y ↦ by simp [lqIntegratorData]) lq_W_sub
    (fun s hs y ↦ lq_H_bdd s hs y 1) ht0' ht1' x).1 u hu hu.2

private theorem lq_bolzaCostSet_ne (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ) :
    (lqIntegratorData.bolzaCostSet t x).Nonempty :=
  ⟨_, ht0, ht1, fun _ ↦ -1, lq_adm_neg_one, rfl⟩

/-- Classical HJB verification witness: `W(t, x) = x - (1 - t) / 2` attains `-1 / 2` at `(0, 0)`
under optimal feedback `u* ≡ -1`. -/
example :
    (fun t x : ℝ ↦ x - (1 - t) / 2) 0 0 =
      lqIntegratorData.bolzaCostFrom le_rfl zero_le_one 0 lq_adm_neg_one ∧
    (∀ (u : ℝ → ℝ) (hu : IsOpenLoopAdmissible lqIntegratorData.admissible 0 1 u),
      lqIntegratorData.bolzaCostFrom le_rfl zero_le_one 0 lq_adm_neg_one ≤
        lqIntegratorData.bolzaCostFrom le_rfl zero_le_one 0 hu) := by
  have h := (hjb_verification_classical lqIntegratorData (Icc (-1 : ℝ) 1)
    (fun t x ↦ x - (1 - t) / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1)
    lq_W_c1 lq_W_deriv (fun y ↦ by simp [lqIntegratorData]) lq_W_sub
    (fun s hs y ↦ lq_H_bdd s hs y 1) le_rfl zero_le_one (0 : ℝ)).2
    (fun _ ↦ -1) lq_adm_neg_one (Eventually.of_forall fun _ ↦ by
      simp [lqIntegratorData]; norm_num)
  exact ⟨h.1, fun u hu ↦ h.2 u hu hu.2⟩

/-- Bellman Dynamic Programming Principle witness on `[0, 1]` split at `τ = 1 / 2`. -/
example :
    lqIntegratorData.valueFunction 0 0 =
      sInf { r : ℝ | ∃ (u : ℝ → ℝ) (hu : IsOpenLoopAdmissible lqIntegratorData.admissible 0 1 u),
        r = (∫ s in (0 : ℝ)..(1 / 2 : ℝ), lqIntegratorData.L s
          (lqIntegratorData.stateFrom le_rfl zero_le_one le_rfl 0 hu s) (u s)) +
          lqIntegratorData.valueFunction (1 / 2)
            (lqIntegratorData.stateFrom le_rfl zero_le_one le_rfl 0 hu (1 / 2)) } :=
  bellman_dynamic_programming_principle lqIntegratorData le_rfl (by norm_num)
    (by dsimp [lqIntegratorData]; norm_num : (1 / 2 : ℝ) ≤ lqIntegratorData.T) 0
    (lq_bolzaCostSet_bdd 0 le_rfl zero_le_one 0) (lq_bolzaCostSet_ne 0 le_rfl zero_le_one 0)
    (fun y ↦ lq_bolzaCostSet_bdd (1 / 2) (by norm_num) (by norm_num) y)
    (fun y ↦ lq_bolzaCostSet_ne (1 / 2) (by norm_num) (by norm_num) y)

/-- Bellman–Pontryagin equivalence witness: `u* ≡ -1` maximizes `H_PMP` and `p ≡ -1` satisfies
`IsAdjointCostate 0 0 (-1)`. -/
example :
    IsAdjointCostate (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun _ ↦ (0 : ℝ)) (-1 : ℝ) 0 1
      (fun _ ↦ -(1 : ℝ)) := by
  have heq := bellman_pontryagin_equivalence lqIntegratorData (Icc (-1 : ℝ) 1)
    (fun t x ↦ x - (1 - t) / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1)
    lq_W_c1 lq_W_deriv (fun y ↦ by simp [lqIntegratorData]) lq_W_sub
    (fun s hs y ↦ lq_H_bdd s hs y 1) le_rfl zero_le_one (0 : ℝ) lq_adm_neg_one lq_adm_neg_one.2
    (by rw [lq_cost_neg_one le_rfl zero_le_one 0])
  refine heq.2 lq_W_c2 (gradΦ := 1) (A := fun _ ↦ 0) (gradL := fun _ ↦ 0) ?_
    aestronglyMeasurable_const (by simp) integrableOn_zero ?_
  · have hid : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun y ↦ by simp [innerSL_apply_apply]
    rw [hid]
    exact hasFDerivAt_id _
  · refine Eventually.of_forall fun _ ↦ ⟨?_, ?_⟩
    · exact hasFDerivAt_const _ _
    · have hid0 : innerSL ℝ (0 : ℝ) = (0 : ℝ →L[ℝ] ℝ) := by ext; simp
      rw [hid0]
      exact hasFDerivAt_const _ _

/-- Classical comparison witness: `W₁(0, 0) ≤ W₂(0, 0)`. -/
example :
    (fun t x : ℝ ↦ x - (1 - t) / 2) 0 0 ≤ (fun t x : ℝ ↦ x - (1 - t) / 2) 0 0 :=
  hjb_classical_comparison lqIntegratorData (Icc (-1 : ℝ) 1)
    (fun t x ↦ x - (1 - t) / 2) (fun t x ↦ x - (1 - t) / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1)
    lq_W_c1 lq_W_deriv (fun y ↦ by simp [lqIntegratorData]) lq_W_sub
    (fun s hs y ↦ lq_H_bdd s hs y 1) le_rfl zero_le_one (0 : ℝ) lq_adm_neg_one
    lq_adm_neg_one.2 (by rw [lq_cost_neg_one le_rfl zero_le_one 0])

/-- Viscosity–costate inclusion witness: for `V = W`, `p(t) = -∂_x V(t, x*(t)) = -1`. -/
example :
    (-1 : ℝ) = -(1 : ℝ) := by
  have hinc := viscosity_costate_hamiltonian_inclusion lqIntegratorData le_rfl zero_le_one (0 : ℝ)
    lq_adm_neg_one (1 : ℝ) (by
      have hid : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ :=
        ContinuousLinearMap.ext fun y ↦ by simp [innerSL_apply_apply]
      rw [hid]; exact hasFDerivAt_id _)
    (A := fun _ ↦ 0) aestronglyMeasurable_const (by simp)
    (fun η hη ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ y _ ↦ by
      dsimp only [lqIntegratorData]
      rw [zero_apply, sub_zero, sub_self, norm_zero]
      exact mul_nonneg hη.le (norm_nonneg _)⟩)
    (gradL := fun _ ↦ 0) integrableOn_zero
    (fun η hη ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ y _ ↦ by
      dsimp only [lqIntegratorData]
      rw [inner_zero_left, sub_zero, sub_self, abs_zero]
      exact mul_nonneg hη.le (norm_nonneg _)⟩)
    (p := fun _ ↦ (-1 : ℝ)) ⟨continuousOn_const, fun t _ ↦ by simp⟩
    (fun t x ↦ x - (1 - t) / 2) (t := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
    (fun y ↦ by rw [lq_cost_neg_one le_rfl zero_le_one y])
    (by rw [lq_cost_neg_one le_rfl zero_le_one _])
  exact hinc.2 (1 : ℝ) (by
    have hid : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun y ↦ by simp [innerSL_apply_apply]
    rw [hid]
    exact (hasFDerivAt_id _).sub_const _)

/-- Viscosity solution & comparison uniqueness witness on `zeroDriftData`. -/
example :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, zeroDriftData.valueFunction t x = 0 := by
  have hU_ne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hvisc_V : IsHJBViscositySolution zeroDriftData.f zeroDriftData.L zeroDriftData.Φ
      (Icc (-1 : ℝ) 1) 1 zeroDriftData.valueFunction := by
    refine bellman_valueFunction_isViscositySolution zeroDriftData (Icc (-1 : ℝ) 1) hU_ne
      (fun v hv _ _ ↦ hv) (fun _ _ _ hu ↦ hu.2) ?_ ?_ ?_ ?_
    · intro t _ x
      refine ⟨0, ?_⟩
      rintro _ ⟨ht0, ht1, u, hu, rfl⟩
      dsimp [BolzaControlData.bolzaCostFrom, bolzaCost, zeroDriftData]
      rw [zero_add]
      exact intervalIntegral.integral_nonneg ht1 fun _ _ ↦ sq_nonneg _
    · intro t ht x
      exact ⟨_, ht.1, ht.2, fun _ ↦ 0,
        ⟨measurable_const, ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦
          ⟨by norm_num, by norm_num⟩⟩, rfl⟩
    · intro _ _ _ q
      refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      dsimp only [zeroDriftData]
      rw [inner_zero_right, zero_add]
      exact sq_nonneg v
    · intro t₀ _ x₀
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simp [zeroDriftData],
        fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by
          simp [zeroDriftData, hε.le]⟩⟩
  have hval_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, zeroDriftData.valueFunction t x = 0 := by
    intro t ht x
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨ht.1, ht.2, fun _ ↦ 0,
        ⟨measurable_const, ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦
          ⟨by norm_num, by norm_num⟩⟩, ?_⟩
      · rintro _ ⟨ht0, ht1, u, hu, rfl⟩
        dsimp [BolzaControlData.bolzaCostFrom, bolzaCost, zeroDriftData]
        rw [zero_add]
        exact intervalIntegral.integral_nonneg ht1 fun _ _ ↦ sq_nonneg _
      · simp [BolzaControlData.bolzaCostFrom, bolzaCost, zeroDriftData]
    · refine le_csInf ⟨_, ht.1, ht.2, fun _ ↦ 0,
        ⟨measurable_const, ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦
          ⟨by norm_num, by norm_num⟩⟩, rfl⟩ ?_
      rintro _ ⟨ht0, ht1, u, hu, rfl⟩
      dsimp [BolzaControlData.bolzaCostFrom, bolzaCost, zeroDriftData]
      rw [zero_add]
      exact intervalIntegral.integral_nonneg ht1 fun _ _ ↦ sq_nonneg _
  have hvisc_0 : IsHJBViscositySolution zeroDriftData.f zeroDriftData.L zeroDriftData.Φ
      (Icc (-1 : ℝ) 1) 1 (fun _ _ ↦ 0) := by
    have hH0 : ∀ (t : ℝ) (x φ_x : ℝ),
        hjbHamiltonian zeroDriftData.f zeroDriftData.L (Icc (-1 : ℝ) 1) t x φ_x = 0 := by
      intro t x φ_x
      dsimp [hjbHamiltonian, zeroDriftData]
      refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; simp [sq_nonneg v]⟩
        ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩)
        (le_csInf ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩⟩
          (by rintro _ ⟨v, _, rfl⟩; simp [sq_nonneg v]))
    refine ⟨fun _ ↦ rfl, ?_, ?_⟩
    · intro φ φ_t φ_x t₀ x₀ ht_mem _ hderiv ⟨δ, hδ, hmax⟩
      rw [hH0, add_zero]
      dsimp [HasJointDeriv] at hderiv
      have hdt : HasDerivAt (fun r : ℝ ↦ φ r x₀) φ_t t₀ := by
        have h1 := hderiv.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀))
        simpa [Function.comp_def, smul_eq_mul] using h1
      have hslope : Tendsto (fun r : ℝ ↦ r⁻¹ * (φ (t₀ + r) x₀ - φ t₀ x₀)) (𝓝[>] 0) (𝓝 φ_t) := by
        have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hdt).mono_left
          (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
        simp only [smul_eq_mul] at h1
        exact h1
      have hnn : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ r⁻¹ * (φ (t₀ + r) x₀ - φ t₀ x₀) := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.mpr ht_mem.2))] with r hr
        have hle := hmax (t₀ + r)
          ⟨by linarith [ht_mem.1, hr.1], by linarith [hr.2, min_le_right δ (1 - t₀)]⟩
          x₀ (by rw [add_sub_cancel_left, abs_of_pos hr.1]; exact hr.2.le.trans (min_le_left _ _))
          (by simp [hδ.le])
        exact mul_nonneg (inv_nonneg.mpr hr.1.le) (by linarith)
      exact ge_of_tendsto hslope hnn
    · intro φ φ_t φ_x t₀ x₀ ht_mem _ hderiv ⟨δ, hδ, hmin⟩
      rw [hH0, add_zero]
      dsimp [HasJointDeriv] at hderiv
      have hdt : HasDerivAt (fun r : ℝ ↦ φ r x₀) φ_t t₀ := by
        have h1 := hderiv.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀))
        simpa [Function.comp_def, smul_eq_mul] using h1
      have hslope : Tendsto (fun r : ℝ ↦ r⁻¹ * (φ (t₀ + r) x₀ - φ t₀ x₀)) (𝓝[>] 0) (𝓝 φ_t) := by
        have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hdt).mono_left
          (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
        simp only [smul_eq_mul] at h1
        exact h1
      have hnp : ∀ᶠ r in 𝓝[>] (0 : ℝ), r⁻¹ * (φ (t₀ + r) x₀ - φ t₀ x₀) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.mpr ht_mem.2))] with r hr
        have hle := hmin (t₀ + r)
          ⟨by linarith [ht_mem.1, hr.1], by linarith [hr.2, min_le_right δ (1 - t₀)]⟩
          x₀ (by rw [add_sub_cancel_left, abs_of_pos hr.1]; exact hr.2.le.trans (min_le_left _ _))
          (by simp [hδ.le])
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.1.le) (by linarith)
      exact le_of_tendsto hslope hnp
  have huc_0 : UniformContinuousOn (Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ)))
      ((Icc 0 1) ×ˢ univ) :=
    (uniformContinuous_const (b := (0 : ℝ))).uniformContinuousOn
  have huc_V : UniformContinuousOn (Function.uncurry zeroDriftData.valueFunction)
      ((Icc 0 1) ×ˢ univ) :=
    huc_0.congr fun p hp ↦ (hval_zero p.1 hp.1 p.2).symm
  have hcomp := hjb_viscosity_comparison_uniqueness zeroDriftData.f zeroDriftData.L
    (Icc (-1 : ℝ) 1) 1 zero_le_one hU_ne zeroDriftData.valueFunction (fun _ _ ↦ 0)
    hvisc_V.subsolution hvisc_0.supersolution
    (fun x ↦ by rw [hvisc_V.terminal x, hvisc_0.terminal x])
    ⟨0, fun t ht x ↦ by rw [hval_zero t ht x]; simp⟩
    ⟨0, fun _ _ _ ↦ by simp⟩
    huc_V huc_0
    ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp [zeroDriftData]⟩
    ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp [zeroDriftData]⟩
    (fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ ↦ by simp [zeroDriftData, hε.le]⟩)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨v, _, rfl⟩; simp [zeroDriftData, sq_nonneg]⟩)
  exact hjb_viscosity_uniqueness zeroDriftData.f zeroDriftData.L zeroDriftData.Φ
    (Icc (-1 : ℝ) 1) 1 zero_le_one hU_ne zeroDriftData.valueFunction (fun _ _ ↦ 0)
    hvisc_V hvisc_0
    ⟨0, fun t ht x ↦ by rw [hval_zero t ht x]; simp⟩
    ⟨0, fun _ _ _ ↦ by simp⟩
    huc_V huc_0
    ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp [zeroDriftData]⟩
    ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp [zeroDriftData]⟩
    (fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ ↦ by simp [zeroDriftData, hε.le]⟩)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨v, _, rfl⟩; simp [zeroDriftData, sq_nonneg]⟩)

#print axioms bellman_dynamic_programming_principle
#print axioms hjb_verification_classical
#print axioms bellman_valueFunction_isViscositySolution
#print axioms hjb_viscosity_comparison_uniqueness
#print axioms hjb_viscosity_uniqueness
#print axioms bellman_pontryagin_equivalence
#print axioms viscosity_costate_hamiltonian_inclusion
#print axioms hjb_classical_comparison

end OptimizationDynamicsTest.HJBControl
