/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import OptimizationDynamics.OptimalControl.FeedbackPolicies

/-! # Finite-horizon Bolza, Mayer, and Lagrange cost functionals

Continuous-time finite-horizon optimal control cost functionals on arbitrary complete real Banach
spaces, upgrading roadmap item **13.09** beyond discrete running and terminal costs and bridging
directly to continuous-time feedback policies (**13.07**):

## Main results
- `OptimizationDynamics.OptimalControl.bolza_eq_mayer_reduction`: exact augmented-state
  Bolza-to-Mayer reduction via the absolutely continuous running-cost accumulator.
- `OptimizationDynamics.OptimalControl.bolza_eq_lagrange_reduction`: exact Bolza-to-Lagrange
  reduction for `C¹` terminal costs via the fundamental theorem of calculus.
- `OptimizationDynamics.OptimalControl.bolza_cost_mono`: monotonicity of `reducedBolzaCost` under
  pointwise terminal and a.e. running cost ordering.
- `OptimizationDynamics.OptimalControl.bolza_cost_concat_add`: exact switching-time additivity of
  `reducedBolzaCost` under open-loop control concatenation.
- `OptimizationDynamics.OptimalControl.bolza_cost_lipschitz_stability`: joint Lipschitz/Grönwall
  stability of `reducedBolzaCost` in initial state, control-field residual, and cost residuals.
- `OptimizationDynamics.OptimalControl.bolza_value_comparison`: comparison principle for the
  optimal finite-horizon open-loop Bolza value function.
- `OptimizationDynamics.OptimalControl.bolza_value_lipschitz_in_state`: explicit Lipschitz
  regularity of the finite-horizon optimal value function in the initial state.
- `OptimizationDynamics.OptimalControl.inf_feedback_cost_eq_inf_open_loop_cost`: exact equality of
  achievable cost sets and optimal finite-horizon Bolza values over feedback vs open-loop policies.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace OptimizationDynamics.OptimalControl

section CostDefs

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pure terminal (Mayer) finite-horizon cost `Φ (x b)`. -/
def mayerCost (Φ : E → ℝ) (b : ℝ) (x : ℝ → E) : ℝ :=
  Φ (x b)

/-- Pure running (Lagrange) finite-horizon cost `∫ t in a..b, L t (x t) (u t)`. -/
def lagrangeCost (L : ℝ → E → U → ℝ) (a b : ℝ) (x : ℝ → E) (u : ℝ → U) : ℝ :=
  ∫ t in a..b, L t (x t) (u t)

/-- Set of achievable finite-horizon Bolza costs over all admissible open-loop controls. -/
def openLoopCostSet [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ)
    (Φ : E → ℝ) (x₀ : E) : Set ℝ :=
  {J : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
    J = reducedBolzaCost S L Φ x₀ hu}

/-- Set of achievable finite-horizon Bolza costs over all admissible closed-loop feedback
policies. -/
def feedbackCostSet [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ)
    (Φ : E → ℝ) (x₀ : E) : Set ℝ :=
  {J : ℝ | ∃ (k_π : ℝ → ℝ) (π : ℝ → E → U) (hπ : IsFeedbackAdmissible S k_π π),
    J = bolzaCost L Φ S.a S.b (feedbackClosedLoopState S hπ x₀)
      (feedbackControlRealization S hπ x₀)}

/-- Optimal finite-horizon Bolza value over admissible open-loop policies. -/
def bolzaValueOpenLoop [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ)
    (Φ : E → ℝ) (x₀ : E) : ℝ :=
  sInf (openLoopCostSet S L Φ x₀)

/-- Optimal finite-horizon Bolza value over admissible closed-loop feedback policies. -/
def bolzaValueFeedback [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ)
    (Φ : E → ℝ) (x₀ : E) : ℝ :=
  sInf (feedbackCostSet S L Φ x₀)

end CostDefs

section ReductionsAndProperties

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace U]

/-- **Bolza-to-Mayer reduction via state augmentation.** Augmenting the state `x` by the scalar
running-cost accumulator `z t = ∫ s in S.a..t, L s (x s) (u s)` yields an absolutely continuous
augmented trajectory `(x, z)` in `E × ℝ` solving `z a = 0` and
`HasDerivAt (x, z) (f t (x t) (u t), L t (x t) (u t)) t` a.e. on `[S.a, S.b]`, whose pure Mayer
cost `Φ (x b) + z b` equals `reducedBolzaCost S L Φ x₀ hu`. -/
@[main_result, folklore]
theorem bolza_eq_mayer_reduction
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    (x₀ : E) {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hL_int : IntegrableOn (fun t ↦ L t (S.state x₀ hu t) (u t)) (Icc S.a S.b) volume) :
    let x := S.state x₀ hu
    let z : ℝ → ℝ := fun t ↦ ∫ s in S.a..t, L s (x s) (u s)
    let Φ_aug : E × ℝ → ℝ := fun p ↦ Φ p.1 + p.2
    z S.a = 0 ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (x t, z t)) S.a S.b ∧
      (∀ᵐ t ∂volume.restrict (Icc S.a S.b),
        HasDerivAt (fun r ↦ (x r, z r)) (S.f t (x t) (u t), L t (x t) (u t)) t) ∧
      reducedBolzaCost S L Φ x₀ hu = mayerCost Φ_aug S.b (fun t ↦ (x t, z t)) := by
  intro x z Φ_aug
  have hI : IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume S.a S.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hL_int
  have hz_ac : AbsolutelyContinuousOnInterval z S.a S.b :=
    hI.absolutelyContinuousOnInterval_intervalIntegral_banach left_mem_uIcc
  have hx_ac : AbsolutelyContinuousOnInterval x S.a S.b :=
    S.state_absolutelyContinuousOnInterval x₀ hu
  have hpair_ac : AbsolutelyContinuousOnInterval (fun t ↦ (x t, z t)) S.a S.b :=
    AbsolutelyContinuousOnInterval.prodMk hx_ac hz_ac
  have hz_der : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), HasDerivAt z (L t (x t) (u t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hI.ae_hasDerivAt_integral] with t ht hm
    exact ht (by rwa [uIcc_of_le S.hab]) S.a left_mem_uIcc
  refine ⟨intervalIntegral.integral_same, hpair_ac, ?_, rfl⟩
  filter_upwards [S.state_ae_hasDerivAt x₀ hu, hz_der] with t hxt hzt
  exact hxt.prodMk hzt

/-- **Bolza-to-Lagrange reduction for `C¹` terminal costs.** On any complete real Banach space `E`,
if `Φ : E → ℝ` is `C¹`, then the fundamental theorem of calculus along `S.state x₀ hu`
converts `reducedBolzaCost S L Φ x₀ hu` into `Φ x₀` plus the pure Lagrange integral of the
modified running
cost `L t (x t) (u t) + fderiv ℝ Φ (x t) (S.f t (x t) (u t))`. -/
@[main_result, folklore]
theorem bolza_eq_lagrange_reduction
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ) {Φ : E → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hL_int : IntegrableOn (fun t ↦ L t (S.state x₀ hu t) (u t)) (Icc S.a S.b) volume) :
    let x := S.state x₀ hu
    let L_mod : ℝ → E → U → ℝ := fun t y v ↦ L t y v + fderiv ℝ Φ y (S.f t y v)
    reducedBolzaCost S L Φ x₀ hu = Φ x₀ + lagrangeCost L_mod S.a S.b x u := by
  intro x L_mod
  have hx_ac : AbsolutelyContinuousOnInterval x S.a S.b :=
    S.state_absolutelyContinuousOnInterval x₀ hu
  have hΦ_loc : LocallyLipschitz Φ := hΦ.locallyLipschitz
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Φ (x t)) S.a S.b := by
    have hloc : LocallyLipschitzOn (x '' uIcc S.a S.b) Φ := fun y _ ↦ by
      obtain ⟨K, s, hs, hLip⟩ := hΦ_loc y
      exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hLip⟩
    obtain ⟨K, hLip⟩ :=
      hloc.exists_lipschitzOnWith_of_compact
        (isCompact_uIcc.image_of_continuousOn hx_ac.continuousOn)
    exact hLip.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx_ac
  have hftc : (∫ t in S.a..S.b, deriv (fun r ↦ Φ (x r)) t) = Φ (x S.b) - Φ (x S.a) :=
    hcomp_ac.integral_deriv_eq_sub
  have hder_eq : ∀ᵐ t ∂volume.restrict (uIoc S.a S.b),
      deriv (fun r ↦ Φ (x r)) t = fderiv ℝ Φ (x t) (S.f t (x t) (u t)) := by
    have hsub : uIoc S.a S.b ⊆ Icc S.a S.b := by
      rw [uIoc_of_le S.hab]; exact Ioc_subset_Icc_self
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (S.state_ae_hasDerivAt x₀ hu)]
      with t hxt
    have hfd : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t) :=
      (hΦ.differentiable one_ne_zero (x t)).hasFDerivAt
    exact (hfd.comp_hasDerivAt t hxt).deriv
  have hderiv_int : IntervalIntegrable (fun t ↦ deriv (fun r ↦ Φ (x r)) t) volume S.a S.b :=
    hcomp_ac.intervalIntegrable_deriv
  have hΦ_int :
      IntervalIntegrable (fun t ↦ fderiv ℝ Φ (x t) (S.f t (x t) (u t))) volume S.a S.b :=
    hderiv_int.congr_ae (hder_eq.mono fun _ h ↦ h)
  have hL_ii : IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume S.a S.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hL_int
  have hftc' :
      (∫ t in S.a..S.b, fderiv ℝ Φ (x t) (S.f t (x t) (u t))) = Φ (x S.b) - Φ x₀ := by
    rw [← intervalIntegral.integral_congr_ae (by
      rw [ae_restrict_iff' measurableSet_uIoc] at hder_eq
      exact hder_eq), hftc]
    dsimp only [x]
    rw [S.state_initial x₀ hu]
  dsimp only [reducedBolzaCost, bolzaCost, lagrangeCost, L_mod]
  rw [intervalIntegral.integral_add hL_ii hΦ_int, hftc']
  ring

/-- **Monotonicity of finite-horizon Bolza costs.** If `Φ₁ ≤ Φ₂` pointwise and `L₁ ≤ L₂` a.e.
along `S.state x₀ hu`, then `reducedBolzaCost S L₁ Φ₁ x₀ hu ≤ reducedBolzaCost S L₂ Φ₂ x₀ hu`. -/
@[main_result, folklore]
theorem bolza_cost_mono
    (S : ControlledCaratheodorySystem E U)
    {L₁ L₂ : ℝ → E → U → ℝ} {Φ₁ Φ₂ : E → ℝ}
    (x₀ : E) {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hL₁_int : IntegrableOn (fun t ↦ L₁ t (S.state x₀ hu t) (u t)) (Icc S.a S.b) volume)
    (hL₂_int : IntegrableOn (fun t ↦ L₂ t (S.state x₀ hu t) (u t)) (Icc S.a S.b) volume)
    (hΦ_le : Φ₁ (S.state x₀ hu S.b) ≤ Φ₂ (S.state x₀ hu S.b))
    (hL_le : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      L₁ t (S.state x₀ hu t) (u t) ≤ L₂ t (S.state x₀ hu t) (u t)) :
    reducedBolzaCost S L₁ Φ₁ x₀ hu ≤ reducedBolzaCost S L₂ Φ₂ x₀ hu := by
  dsimp only [reducedBolzaCost, bolzaCost]
  refine add_le_add hΦ_le ?_
  refine intervalIntegral.integral_mono_ae_restrict S.hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hL₁_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hL₂_int) hL_le

/-- **Concatenation additivity of finite-horizon Bolza costs.** Switching from open-loop control
`u` to `v` at `τ ∈ [S.a, S.b]` splits `reducedBolzaCost` additively into the prefix Lagrange cost
under `u` on `[S.a, τ]` plus the suffix Bolza cost under `v` on `[τ, S.b]`.
Adapted from [bellman1957] (differs from the discrete-time Bellman recursion by establishing
exact continuous-time Carathéodory switching-time additivity on arbitrary real Banach spaces). -/
@[main_result, cite bellman1957 "Continuous-time Bolza cost additivity" (relation := adapted)]
theorem bolza_cost_concat_add
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    (x₀ : E) {τ : ℝ} (hτ : τ ∈ Icc S.a S.b)
    {u v : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hv : IsOpenLoopAdmissible S.admissible S.a S.b v)
    (hL_int : let w := switchControl (Ioc τ S.b) u v
      have hw : IsOpenLoopAdmissible S.admissible S.a S.b w :=
        isOpenLoopAdmissible_switch measurableSet_Ioc hu hv
      IntegrableOn (fun t ↦ L t (S.state x₀ hw t) (w t)) (Icc S.a S.b) volume) :
    let w := switchControl (Ioc τ S.b) u v
    have hw : IsOpenLoopAdmissible S.admissible S.a S.b w :=
      isOpenLoopAdmissible_switch measurableSet_Ioc hu hv
    reducedBolzaCost S L Φ x₀ hw =
      lagrangeCost L S.a τ (S.state x₀ hu) u +
        bolzaCost L Φ τ S.b (S.state x₀ hw) v := by
  intro w hw
  have hleft : EqOn (S.state x₀ hw) (S.state x₀ hu) (Icc S.a τ) :=
    (S.controlToState_concat x₀ hτ hu hv).1
  have hsplit : (∫ t in S.a..S.b, L t (S.state x₀ hw t) (w t)) =
      (∫ t in S.a..τ, L t (S.state x₀ hw t) (w t)) +
        ∫ t in τ..S.b, L t (S.state x₀ hw t) (w t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hL_int.mono_set (Icc_subset_Icc_right hτ.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).mpr
        (hL_int.mono_set (Icc_subset_Icc_left hτ.1)))).symm
  have hI1 : (∫ t in S.a..τ, L t (S.state x₀ hw t) (w t)) =
      ∫ t in S.a..τ, L t (S.state x₀ hu t) (u t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    have htm : t ∈ Ioc S.a τ := uIoc_of_le hτ.1 ▸ ht
    have hnot : t ∉ Ioc τ S.b := fun hm ↦ by linarith [hm.1, htm.2]
    simp only [w, switchControl, hnot, ↓reduceIte, hleft (Ioc_subset_Icc_self htm)]
  have hI2 : (∫ t in τ..S.b, L t (S.state x₀ hw t) (w t)) =
      ∫ t in τ..S.b, L t (S.state x₀ hw t) (v t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    have htm : t ∈ Ioc τ S.b := uIoc_of_le hτ.2 ▸ ht
    simp only [w, switchControl, htm, ↓reduceIte]
  dsimp only [reducedBolzaCost, bolzaCost, lagrangeCost]
  rw [hsplit, hI1, hI2]
  ring

/-- **Joint Lipschitz / Grönwall stability of finite-horizon Bolza costs.** On an arbitrary
complete real Banach space `E`, the difference `|J(x₀, u) - J(y₀, v)|` is bounded explicitly via
the Grönwall state stability bound in terms of `‖x₀ - y₀‖`, the integrated control-field
residual,
and the integrated running-cost control residual. -/
@[main_result, folklore]
theorem bolza_cost_lipschitz_stability
    (S : ControlledCaratheodorySystem E U)
    {L : ℝ → E → U → ℝ} {Φ : E → ℝ} {L_Φ : ℝ} {L_x : ℝ → ℝ}
    (hL_Φ_nn : 0 ≤ L_Φ)
    (hΦ_lip : ∀ x y, |Φ x - Φ y| ≤ L_Φ * ‖x - y‖)
    (hLx_int : IntegrableOn L_x (Icc S.a S.b) volume)
    (hLx_nn : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), 0 ≤ L_x t)
    (hL_xlip : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ u₀ ∈ S.admissible t, ∀ x y, |L t x u₀ - L t y u₀| ≤ L_x t * ‖x - y‖)
    (x₀ y₀ : E) {u v : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hv : IsOpenLoopAdmissible S.admissible S.a S.b v)
    (hLu_int : IntegrableOn (fun t ↦ L t (S.state x₀ hu t) (u t)) (Icc S.a S.b) volume)
    (hLv_int : IntegrableOn (fun t ↦ L t (S.state y₀ hv t) (v t)) (Icc S.a S.b) volume)
    (hres_int : IntegrableOn
      (fun t ↦ |L t (S.state y₀ hv t) (u t) - L t (S.state y₀ hv t) (v t)|)
      (Icc S.a S.b) volume) :
    |reducedBolzaCost S L Φ x₀ hu - reducedBolzaCost S L Φ y₀ hv| ≤
      (L_Φ + ∫ t in S.a..S.b, L_x t) *
        Real.exp (∫ t in S.a..S.b, S.k t) *
        (‖x₀ - y₀‖ + ∫ t in S.a..S.b,
          ‖S.f t (S.state y₀ hv t) (u t) - S.f t (S.state y₀ hv t) (v t)‖) +
        ∫ t in S.a..S.b, |L t (S.state y₀ hv t) (u t) - L t (S.state y₀ hv t) (v t)| := by
  let xu := S.state x₀ hu
  let xv := S.state y₀ hv
  set D : ℝ :=
    ‖x₀ - y₀‖ + ∫ t in S.a..S.b, ‖S.f t (xv t) (u t) - S.f t (xv t) (v t)‖
  set E_k : ℝ := Real.exp (∫ t in S.a..S.b, S.k t)
  have hD_nn : 0 ≤ D := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg S.hab fun _ _ ↦ norm_nonneg _)
  have hEk_nn : 0 ≤ E_k := (Real.exp_pos _).le
  have hstate_le : ∀ t ∈ Icc S.a S.b, ‖xu t - xv t‖ ≤ D * E_k := by
    intro t ht
    have h1 := S.controlToState_norm_sub_le x₀ y₀ hu hv ht
    have hf_u := S.isCaratheodoryLipschitzOn hu
    have hf_v := S.isCaratheodoryLipschitzOn hv
    have hfres_int : IntegrableOn (fun s ↦ ‖S.f s (xv s) (u s) - S.f s (xv s) (v s)‖)
        (Icc S.a S.b) :=
      ((hf_u.integrableOn_comp (S.continuousOn_state y₀ hv)).sub
        (hf_v.integrableOn_comp (S.continuousOn_state y₀ hv))).norm
    have hres_mono : (∫ s in S.a..t, ‖S.f s (xv s) (u s) - S.f s (xv s) (v s)‖) ≤
        ∫ s in S.a..S.b, ‖S.f s (xv s) (u s) - S.f s (xv s) (v s)‖ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hfres_int.mono_set (Icc_subset_Icc_right ht.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (hfres_int.mono_set (Icc_subset_Icc_left ht.1)))
      have htail : 0 ≤ ∫ s in t..S.b, ‖S.f s (xv s) (u s) - S.f s (xv s) (v s)‖ :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ norm_nonneg _
      linarith
    have hk_mono : (∫ s in S.a..t, S.k s) ≤ ∫ s in S.a..S.b, S.k s := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_right ht.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_left ht.1)))
      have htail : 0 ≤ ∫ s in t..S.b, S.k s :=
        intervalIntegral.integral_nonneg_of_ae_restrict ht.2
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) S.hk_nn)
      linarith
    calc ‖xu t - xv t‖
        ≤ (‖x₀ - y₀‖ + ∫ s in S.a..t, ‖S.f s (xv s) (u s) - S.f s (xv s) (v s)‖) *
            Real.exp (∫ s in S.a..t, S.k s) := h1
      _ ≤ D * E_k := mul_le_mul (add_le_add le_rfl hres_mono)
            (Real.exp_le_exp.mpr hk_mono) (Real.exp_pos _).le hD_nn
  have hterm_le : |Φ (xu S.b) - Φ (xv S.b)| ≤ L_Φ * (D * E_k) :=
    (hΦ_lip (xu S.b) (xv S.b)).trans
      (mul_le_mul_of_nonneg_left (hstate_le S.b (right_mem_Icc.mpr S.hab)) hL_Φ_nn)
  have hrun_sub_eq :
      (∫ t in S.a..S.b, L t (xu t) (u t)) - (∫ t in S.a..S.b, L t (xv t) (v t)) =
        ∫ t in S.a..S.b, (L t (xu t) (u t) - L t (xv t) (v t)) :=
    (intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hLu_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hLv_int)).symm
  have hrun_le :
      |(∫ t in S.a..S.b, L t (xu t) (u t)) - (∫ t in S.a..S.b, L t (xv t) (v t))| ≤
        (∫ t in S.a..S.b, L_x t) * (D * E_k) +
          ∫ t in S.a..S.b, |L t (xv t) (u t) - L t (xv t) (v t)| := by
    rw [hrun_sub_eq]
    have habs_le : |∫ t in S.a..S.b, (L t (xu t) (u t) - L t (xv t) (v t))| ≤
        ∫ t in S.a..S.b, |L t (xu t) (u t) - L t (xv t) (v t)| :=
      intervalIntegral.abs_integral_le_integral_abs S.hab
    have hpt : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
        |L t (xu t) (u t) - L t (xv t) (v t)| ≤
          L_x t * (D * E_k) + |L t (xv t) (u t) - L t (xv t) (v t)| := by
      filter_upwards [hL_xlip, hu.2, hLx_nn, ae_restrict_mem measurableSet_Icc]
        with t hxl htu hnn htI
      have htri : |L t (xu t) (u t) - L t (xv t) (v t)| ≤
          |L t (xu t) (u t) - L t (xv t) (u t)| + |L t (xv t) (u t) - L t (xv t) (v t)| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (L t (xu t) (u t) - L t (xv t) (u t))
            (L t (xv t) (u t) - L t (xv t) (v t))
      have hlip_t := (hxl (u t) htu (xu t) (xv t)).trans
        (mul_le_mul_of_nonneg_left (hstate_le t htI) hnn)
      linarith
    have hleft_ii : IntervalIntegrable
        (fun t ↦ |L t (xu t) (u t) - L t (xv t) (v t)|) volume S.a S.b :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr (hLu_int.sub hLv_int)).norm
    have hLx_ii : IntervalIntegrable (fun t ↦ L_x t * (D * E_k)) volume S.a S.b :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hLx_int).mul_const _
    have hres_ii : IntervalIntegrable
        (fun t ↦ |L t (xv t) (u t) - L t (xv t) (v t)|) volume S.a S.b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hres_int
    calc |∫ t in S.a..S.b, (L t (xu t) (u t) - L t (xv t) (v t))|
        ≤ ∫ t in S.a..S.b, |L t (xu t) (u t) - L t (xv t) (v t)| := habs_le
      _ ≤ ∫ t in S.a..S.b, (L_x t * (D * E_k) + |L t (xv t) (u t) - L t (xv t) (v t)|) :=
          intervalIntegral.integral_mono_ae_restrict S.hab hleft_ii (hLx_ii.add hres_ii) hpt
      _ = (∫ t in S.a..S.b, L_x t * (D * E_k)) +
            ∫ t in S.a..S.b, |L t (xv t) (u t) - L t (xv t) (v t)| :=
          intervalIntegral.integral_add hLx_ii hres_ii
      _ = (∫ t in S.a..S.b, L_x t) * (D * E_k) +
            ∫ t in S.a..S.b, |L t (xv t) (u t) - L t (xv t) (v t)| := by
          rw [intervalIntegral.integral_mul_const]
  dsimp only [reducedBolzaCost, bolzaCost]
  have htri : |(Φ (xu S.b) + ∫ t in S.a..S.b, L t (xu t) (u t)) -
      (Φ (xv S.b) + ∫ t in S.a..S.b, L t (xv t) (v t))| ≤
        |Φ (xu S.b) - Φ (xv S.b)| +
          |(∫ t in S.a..S.b, L t (xu t) (u t)) - (∫ t in S.a..S.b, L t (xv t) (v t))| := by
    have : (Φ (xu S.b) + ∫ t in S.a..S.b, L t (xu t) (u t)) -
        (Φ (xv S.b) + ∫ t in S.a..S.b, L t (xv t) (v t)) =
          (Φ (xu S.b) - Φ (xv S.b)) +
            ((∫ t in S.a..S.b, L t (xu t) (u t)) -
              (∫ t in S.a..S.b, L t (xv t) (v t))) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

/-- **Comparison principle for optimal finite-horizon Bolza values.** If `Φ₁ ≤ Φ₂` and `L₁ ≤ L₂`
a.e. along every admissible trajectory from `x₀`, then
`bolzaValueOpenLoop S L₁ Φ₁ x₀ ≤ bolzaValueOpenLoop S L₂ Φ₂ x₀`. -/
@[main_result, folklore]
theorem bolza_value_comparison
    (S : ControlledCaratheodorySystem E U)
    {L₁ L₂ : ℝ → E → U → ℝ} {Φ₁ Φ₂ : E → ℝ} (x₀ : E)
    (hne : (openLoopCostSet S L₂ Φ₂ x₀).Nonempty)
    (hbdd : BddBelow (openLoopCostSet S L₁ Φ₁ x₀))
    (hL₁_int : ∀ {u} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
      IntegrableOn (fun t ↦ L₁ t (S.state x₀ hu t) (u t)) (Icc S.a S.b) volume)
    (hL₂_int : ∀ {u} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
      IntegrableOn (fun t ↦ L₂ t (S.state x₀ hu t) (u t)) (Icc S.a S.b) volume)
    (hΦ_le : ∀ x, Φ₁ x ≤ Φ₂ x)
    (hL_le : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ x, ∀ u₀ ∈ S.admissible t, L₁ t x u₀ ≤ L₂ t x u₀) :
    bolzaValueOpenLoop S L₁ Φ₁ x₀ ≤ bolzaValueOpenLoop S L₂ Φ₂ x₀ := by
  refine le_csInf hne fun J hJ ↦ ?_
  obtain ⟨u, hu, rfl⟩ := hJ
  have hmono : reducedBolzaCost S L₁ Φ₁ x₀ hu ≤ reducedBolzaCost S L₂ Φ₂ x₀ hu := by
    refine bolza_cost_mono S x₀ hu (hL₁_int hu) (hL₂_int hu) (hΦ_le _) ?_
    filter_upwards [hL_le, hu.2] with t hlt htu
    exact hlt (S.state x₀ hu t) (u t) htu
  exact (csInf_le hbdd ⟨u, hu, rfl⟩).trans hmono

/-- **Lipschitz regularity of the finite-horizon optimal value function in the initial state.** On
any complete real Banach space `E`, if the terminal cost `Φ` is `L_Φ`-Lipschitz and the running
cost `L(t, ·, u)` is `L_x(t)`-Lipschitz uniformly over admissible controls with
`L_x ∈ L¹([a, b])`,
then `x₀ ↦ bolzaValueOpenLoop S L Φ x₀` is Lipschitz with explicit constant
`(L_Φ + ∫ s in S.a..S.b, L_x s) * Real.exp (∫ s in S.a..S.b, S.k s)`.
Adapted from [bardi1997] (differs from the finite-dimensional autonomous statement by treating
nonautonomous Carathéodory–Lipschitz systems on arbitrary complete real Banach spaces). -/
@[main_result, cite bardi1997 "Lipschitz regularity of the finite-horizon value function"
  (relation := adapted)]
theorem bolza_value_lipschitz_in_state
    (S : ControlledCaratheodorySystem E U)
    {L : ℝ → E → U → ℝ} {Φ : E → ℝ} {L_Φ : ℝ} {L_x : ℝ → ℝ}
    (hL_Φ_nn : 0 ≤ L_Φ)
    (hΦ_lip : ∀ x y, |Φ x - Φ y| ≤ L_Φ * ‖x - y‖)
    (hLx_int : IntegrableOn L_x (Icc S.a S.b) volume)
    (hLx_nn : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), 0 ≤ L_x t)
    (hL_xlip : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ u₀ ∈ S.admissible t, ∀ x y, |L t x u₀ - L t y u₀| ≤ L_x t * ‖x - y‖)
    (hL_int : ∀ x₀ {u} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u),
      IntegrableOn (fun t ↦ L t (S.state x₀ hu t) (u t)) (Icc S.a S.b) volume)
    (x₀ y₀ : E)
    (hne : ∃ u : ℝ → U, IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hbdd_x : BddBelow (openLoopCostSet S L Φ x₀))
    (hbdd_y : BddBelow (openLoopCostSet S L Φ y₀)) :
    |bolzaValueOpenLoop S L Φ x₀ - bolzaValueOpenLoop S L Φ y₀| ≤
      (L_Φ + ∫ t in S.a..S.b, L_x t) *
        Real.exp (∫ t in S.a..S.b, S.k t) * ‖x₀ - y₀‖ := by
  set C : ℝ := (L_Φ + ∫ t in S.a..S.b, L_x t) * Real.exp (∫ t in S.a..S.b, S.k t)
  have hone_side : ∀ a b : E, BddBelow (openLoopCostSet S L Φ a) →
      bolzaValueOpenLoop S L Φ a - bolzaValueOpenLoop S L Φ b ≤ C * ‖a - b‖ := by
    intro a b hbdd_a
    obtain ⟨u₀, hu₀⟩ := hne
    have hne_b : (openLoopCostSet S L Φ b).Nonempty := ⟨_, u₀, hu₀, rfl⟩
    suffices h :
        bolzaValueOpenLoop S L Φ a - C * ‖a - b‖ ≤ bolzaValueOpenLoop S L Φ b by linarith
    refine le_csInf hne_b fun J hJ ↦ ?_
    obtain ⟨u, hu, rfl⟩ := hJ
    have hres_zero : IntegrableOn
        (fun t ↦ |L t (S.state b hu t) (u t) - L t (S.state b hu t) (u t)|)
        (Icc S.a S.b) volume := by
      simpa only [sub_self, abs_zero] using integrableOn_zero
    have hstab := bolza_cost_lipschitz_stability S hL_Φ_nn hΦ_lip hLx_int hLx_nn hL_xlip
      a b hu hu (hL_int a hu) (hL_int b hu) hres_zero
    simp only [sub_self, norm_zero, abs_zero, intervalIntegral.integral_zero, add_zero] at hstab
    have hinf_le : bolzaValueOpenLoop S L Φ a ≤ reducedBolzaCost S L Φ a hu :=
      csInf_le hbdd_a ⟨u, hu, rfl⟩
    have hdiff : reducedBolzaCost S L Φ a hu - reducedBolzaCost S L Φ b hu ≤ C * ‖a - b‖ :=
      (le_abs_self _).trans hstab
    linarith
  have h1 := hone_side x₀ y₀ hbdd_x
  have h2 := hone_side y₀ x₀ hbdd_y
  rw [norm_sub_rev] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Exact equivalence of deterministic feedback and open-loop finite-horizon Bolza values.**
On any complete real Banach space `E`, the set of achievable finite-horizon Bolza costs over
admissible closed-loop feedback policies equals the set of achievable costs over admissible
open-loop policies identically, and therefore `bolzaValueFeedback S L Φ x₀ = bolzaValueOpenLoop S
L Φ x₀` unconditionally.
Adapted from [bardi1997] (differs from the discrete-time dynamic-programming formulation by
establishing exact deterministic value equality for Carathéodory–Lipschitz systems on arbitrary
complete real Banach spaces). -/
@[main_result, cite bardi1997 "Equivalence of open-loop and feedback optimal values"
  (relation := adapted)]
theorem inf_feedback_cost_eq_inf_open_loop_cost
    (S : ControlledCaratheodorySystem E U)
    (L : ℝ → E → U → ℝ) (Φ : E → ℝ) (x₀ : E) :
    feedbackCostSet S L Φ x₀ = openLoopCostSet S L Φ x₀ ∧
      bolzaValueFeedback S L Φ x₀ = bolzaValueOpenLoop S L Φ x₀ := by
  have hset : feedbackCostSet S L Φ x₀ = openLoopCostSet S L Φ x₀ := by
    ext J
    constructor
    · rintro ⟨k_π, π, hπ, rfl⟩
      obtain ⟨hu, heq⟩ := feedback_open_loop_realization S hπ x₀
      refine ⟨feedbackControlRealization S hπ x₀, hu, ?_⟩
      dsimp only [reducedBolzaCost, bolzaCost]
      have hb : S.state x₀ hu S.b = feedbackClosedLoopState S hπ x₀ S.b :=
        heq (right_mem_Icc.mpr S.hab)
      have hint : (∫ t in S.a..S.b,
            L t (feedbackClosedLoopState S hπ x₀ t) (feedbackControlRealization S hπ x₀ t)) =
          ∫ t in S.a..S.b, L t (S.state x₀ hu t) (feedbackControlRealization S hπ x₀ t) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
        have htm : t ∈ Icc S.a S.b := Ioc_subset_Icc_self (uIoc_of_le S.hab ▸ ht)
        rw [heq htm]
      rw [hb, hint]
    · rintro ⟨u, hu, rfl⟩
      let π : ℝ → E → U := fun t _ ↦ u t
      have hπ : IsFeedbackAdmissible S S.k π := hu.isFeedbackAdmissible S
      refine ⟨S.k, π, hπ, ?_⟩
      have heq : EqOn (S.state x₀ hu) (feedbackClosedLoopState S hπ x₀) (Icc S.a S.b) :=
        (hπ.caratheodory.eqOn_forwardSol_of_ae_hasDerivAt
          (S.state_absolutelyContinuousOnInterval x₀ hu)
          (S.state_ae_hasDerivAt x₀ hu)
          (S.state_initial x₀ hu))
      have hctrl : feedbackControlRealization S hπ x₀ = u := rfl
      dsimp only [reducedBolzaCost, bolzaCost]
      have hb : S.state x₀ hu S.b = feedbackClosedLoopState S hπ x₀ S.b :=
        heq (right_mem_Icc.mpr S.hab)
      have hint : (∫ t in S.a..S.b, L t (S.state x₀ hu t) (u t)) =
          ∫ t in S.a..S.b, L t (feedbackClosedLoopState S hπ x₀ t) (u t) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
        have htm : t ∈ Icc S.a S.b := Ioc_subset_Icc_self (uIoc_of_le S.hab ▸ ht)
        rw [heq htm]
      rw [hctrl, hb, hint]
  exact ⟨hset, congrArg sInf hset⟩

end ReductionsAndProperties

end OptimizationDynamics.OptimalControl
