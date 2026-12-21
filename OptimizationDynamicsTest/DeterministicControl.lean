/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.OpenLoop
import OptimizationDynamics.OptimalControl.FilippovCesari
import OptimizationDynamics.OptimalControl.Relaxed
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Deterministic Optimal Control Regression Tests (`13.05–13.06`, `13.12–13.13`)

Concrete non-vacuity and non-tautology witnesses for:
- `ControlledCaratheodorySystem`, needle perturbations, and concatenation (`OpenLoop.lean`)
- `filippov_measurable_selection` and `exists_filippov_cesari_optimal_control`
  (`FilippovCesari.lean`)
- `exists_relaxed_optimal_control`, `exists_ordinary_approximation_of_relaxed`, and
  `inf_ordinary_eq_min_relaxed` (`Relaxed.lean`)
-/

noncomputable section

open Set MeasureTheory Filter Topology
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamicsTest.DeterministicControl

/-- Concrete controlled integrator `x' = u` on `[0, 1]` with `u(t) ∈ [-1, 1]`. -/
private def unitIntegrator : ControlledCaratheodorySystem ℝ ℝ :=
  ControlledCaratheodorySystem.ofCaratheodory
    (fun _ _ u ↦ u) 0 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ Icc (-1) 1) zero_le_one
    integrableOn_zero (Eventually.of_forall fun _ ↦ le_rfl)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ continuous_id)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ _ hu₀ ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact hu₀)
    (Eventually.of_forall fun _ _ _ _ _ ↦ by simp)

@[simp] private theorem unitIntegrator_a : unitIntegrator.a = 0 := rfl
@[simp] private theorem unitIntegrator_b : unitIntegrator.b = 1 := rfl
@[simp] private theorem unitIntegrator_f (t x u : ℝ) : unitIntegrator.f t x u = u := rfl

private theorem adm_const_one :
    IsOpenLoopAdmissible unitIntegrator.admissible 0 1 (fun _ ↦ (1 : ℝ)) :=
  ⟨measurable_const, ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ ⟨by norm_num, le_rfl⟩⟩

private theorem adm_const_neg_one :
    IsOpenLoopAdmissible unitIntegrator.admissible 0 1 (fun _ ↦ (-1 : ℝ)) :=
  ⟨measurable_const, ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩

/-- Trajectory of `x' = u` under `u ≡ 1` starting from `0` reaches `1` at `t = 1`. -/
example : unitIntegrator.state (0 : ℝ) adm_const_one 1 = 1 := by
  have h := unitIntegrator.state_eq_add_intervalIntegral (0 : ℝ) adm_const_one ⟨zero_le_one, le_rfl⟩
  change unitIntegrator.state 0 adm_const_one 1 =
      0 + ∫ _ in (0 : ℝ)..1, (1 : ℝ) at h
  simpa using h

/-- Concatenating `u ≡ 1` on `[0, 1/2]` and `v ≡ -1` on `(1/2, 1]` returns to `0` at `t = 1`. -/
example :
    let w := switchControl (Ioc (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
    have hw : IsOpenLoopAdmissible unitIntegrator.admissible 0 1 w :=
      isOpenLoopAdmissible_switch measurableSet_Ioc adm_const_one adm_const_neg_one
    unitIntegrator.state (0 : ℝ) hw 1 = 0 := by
  intro w hw
  have hcat := unitIntegrator.controlToState_concat (0 : ℝ)
    (τ := (1 / 2 : ℝ)) (by simp; norm_num) adm_const_one adm_const_neg_one
  have hhalf_eq : unitIntegrator.state (0 : ℝ) adm_const_one (1 / 2 : ℝ) = 1 / 2 := by
    have h := unitIntegrator.state_eq_add_intervalIntegral (0 : ℝ) adm_const_one
      (t := (1 / 2 : ℝ)) (by simp; norm_num)
    change unitIntegrator.state 0 adm_const_one (1 / 2 : ℝ) =
        0 + ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) at h
    simpa [unitIntegrator] using h
  have h1 := hcat.2 1 (by simp; norm_num)
  change unitIntegrator.state 0 hw 1 =
      unitIntegrator.state 0 adm_const_one (1 / 2 : ℝ) +
        ∫ _ in (1 / 2 : ℝ)..1, (-1 : ℝ) at h1
  rw [hhalf_eq] at h1
  simpa using h1.trans (by norm_num)

/-- Filippov–Cesari witness on `U = [-1, 1]`, `f(t, x, u) = u`, `L(t, x, u) = u^2`, `Φ(x) = -x`. -/
example :
    ∃ (x_opt : ℝ → ℝ) (u_opt : ℝ → Icc (-1 : ℝ) 1),
      IsBolzaAdmissiblePair (fun _ _ (u : Icc (-1 : ℝ) 1) ↦ (u : ℝ)) 0 1 0 x_opt u_opt ∧
      bolzaCost (fun _ _ (u : Icc (-1 : ℝ) 1) ↦ (u : ℝ) ^ 2) (fun x ↦ -x) 0 1 x_opt u_opt ≤
        -(1 / 4 : ℝ) := by
  have : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let f : ℝ → ℝ → Icc (-1 : ℝ) 1 → ℝ := fun _ _ u ↦ (u : ℝ)
  let L : ℝ → ℝ → Icc (-1 : ℝ) 1 → ℝ := fun _ _ u ↦ (u : ℝ) ^ 2
  let Φ : ℝ → ℝ := fun x ↦ -x
  obtain ⟨x_opt, u_opt, hadm_opt, hmin⟩ :=
    exists_filippov_cesari_optimal_control f L Φ zero_lt_one (0 : ℝ)
      (C := 1) zero_le_one
      (continuous_subtype_val.comp continuous_snd)
      ((continuous_subtype_val.comp continuous_snd).pow 2)
      continuous_neg
      (fun _ _ _ u ↦ by
        rw [Real.norm_eq_abs, one_mul]
        exact (abs_le.mpr u.2).trans (by norm_num [norm_nonneg]))
      (fun _ _ _ u ↦ by
        have habs : |(u : ℝ)| ≤ 1 := abs_le.mpr u.2
        have hsq : |(u : ℝ) ^ 2| ≤ 1 := by
          rw [abs_pow]
          simpa using pow_le_one₀ (abs_nonneg _) habs (n := 2)
        exact hsq.trans (by norm_num [norm_nonneg]))
      (fun _ _ _ ↦ by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        rcases hq₁ with ⟨u₁, h1f, h1L⟩
        rcases hq₂ with ⟨u₂, h2f, h2L⟩
        refine ⟨⟨a * u₁ + b * u₂, ?_⟩, ?_, ?_⟩
        · exact convex_Icc (-1 : ℝ) 1 u₁.2 u₂.2 ha hb hab
        · simp [f, h1f, h2f, smul_eq_mul]
        · have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) :=
            (by decide : Even 2).convexOn_pow
          have hineq := hconv.2 (mem_univ (u₁ : ℝ)) (mem_univ (u₂ : ℝ)) ha hb hab
          simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd] at hineq ⊢
          nlinarith [mul_le_mul_of_nonneg_left h1L ha, mul_le_mul_of_nonneg_left h2L hb])
  refine ⟨x_opt, u_opt, hadm_opt, ?_⟩
  let u_half : ℝ → Icc (-1 : ℝ) 1 := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  let x_half : ℝ → ℝ := fun t ↦ t / 2
  have hadm_half : IsBolzaAdmissiblePair f 0 1 0 x_half u_half := by
    refine ⟨measurable_const, by norm_num [x_half], ?_,
      ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_⟩
    · exact (contDiff_id.div_const 2).contDiffOn.absolutelyContinuousOnInterval
    · simpa [x_half, f, u_half] using (hasDerivAt_id t).div_const 2
  have hcost_half : bolzaCost L Φ 0 1 x_half u_half = -(1 / 4 : ℝ) := by
    simp [bolzaCost, L, Φ, x_half, u_half]
    norm_num
  exact (hmin x_half u_half hadm_half).trans_eq hcost_half

/-- Double-well relaxation witness on `U = [-1, 1]`, `L(t, x, u) = |x| + (1 - u^2)^2`, `Φ = 0`:
relaxed infimum equals ordinary infimum `0`. -/
example :
    let f : ℝ → ℝ → Icc (-1 : ℝ) 1 → ℝ := fun _ _ u ↦ (u : ℝ)
    let L : ℝ → ℝ → Icc (-1 : ℝ) 1 → ℝ := fun _ x u ↦ |x| + (1 - (u : ℝ) ^ 2) ^ 2
    let Φ : ℝ → ℝ := fun _ ↦ 0
    ∃ (x_opt : ℝ → ℝ) (ν_opt : ℝ → ProbabilityMeasure (Icc (-1 : ℝ) 1)),
      IsRelaxedAdmissiblePair f 0 1 0 x_opt ν_opt ∧
      sInf {c : ℝ | ∃ (y : ℝ → ℝ) (u : ℝ → Icc (-1 : ℝ) 1),
        IsBolzaAdmissiblePair f 0 1 0 y u ∧ c = bolzaCost L Φ 0 1 y u} =
        relaxedBolzaCost L Φ 0 1 x_opt ν_opt := by
  have : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let f : ℝ → ℝ → Icc (-1 : ℝ) 1 → ℝ := fun _ _ u ↦ (u : ℝ)
  let L : ℝ → ℝ → Icc (-1 : ℝ) 1 → ℝ := fun _ x u ↦ |x| + (1 - (u : ℝ) ^ 2) ^ 2
  let Φ : ℝ → ℝ := fun _ ↦ 0
  have hf_cont : Continuous (fun p : (ℝ × ℝ) × Icc (-1 : ℝ) 1 ↦ f p.1.1 p.1.2 p.2) :=
    continuous_subtype_val.comp continuous_snd
  have hL_cont : Continuous (fun p : (ℝ × ℝ) × Icc (-1 : ℝ) 1 ↦ L p.1.1 p.1.2 p.2) :=
    (continuous_abs.comp (continuous_snd.comp continuous_fst)).add
      ((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).pow 2)).pow 2)
  have hf_growth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x (u : Icc (-1 : ℝ) 1), ‖f t x u‖ ≤ 1 * (1 + ‖x‖) := by
    intro _ _ _ u
    rw [Real.norm_eq_abs, one_mul]
    exact (abs_le.mpr u.2).trans (by norm_num [norm_nonneg])
  have hL_growth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x (u : Icc (-1 : ℝ) 1), |L t x u| ≤ 1 * (1 + ‖x‖) := by
    intro _ _ x u
    have hu1 : (u : ℝ) ^ 2 ≤ 1 := by nlinarith [u.2.1, u.2.2]
    have hnn : 0 ≤ 1 - (u : ℝ) ^ 2 := sub_nonneg.mpr hu1
    have hle1 : 1 - (u : ℝ) ^ 2 ≤ 1 := by linarith [sq_nonneg (u : ℝ)]
    have hsq1 : (1 - (u : ℝ) ^ 2) ^ 2 ≤ 1 := by nlinarith
    have hpos : 0 ≤ |x| + (1 - (u : ℝ) ^ 2) ^ 2 := add_nonneg (abs_nonneg x) (sq_nonneg _)
    dsimp only [L]
    rw [abs_of_nonneg hpos, one_mul, Real.norm_eq_abs]
    linarith
  have hf_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x₂ (u : Icc (-1 : ℝ) 1),
      ‖f t x₁ u - f t x₂ u‖ ≤ 0 * ‖x₁ - x₂‖ := by
    intro _ _ _ _ _; simp [f]
  obtain ⟨x_opt, ν_opt, hadm, _, hinf⟩ :=
    inf_ordinary_eq_min_relaxed f L Φ zero_lt_one (0 : ℝ) (C := 1) (L_x := 0)
      zero_le_one le_rfl hf_cont hL_cont continuous_const hf_growth hL_growth hf_lip
  exact ⟨x_opt, ν_opt, hadm, hinf⟩

#print axioms openLoop_needle_admissible
#print axioms ControlledCaratheodorySystem.existsUnique_controlToState
#print axioms ControlledCaratheodorySystem.controlToState_norm_sub_le
#print axioms ControlledCaratheodorySystem.controlToState_concat
#print axioms filippov_measurable_selection
#print axioms exists_filippov_cesari_optimal_control
#print axioms exists_relaxed_optimal_control
#print axioms exists_ordinary_approximation_of_relaxed
#print axioms inf_ordinary_eq_min_relaxed

end OptimizationDynamicsTest.DeterministicControl
