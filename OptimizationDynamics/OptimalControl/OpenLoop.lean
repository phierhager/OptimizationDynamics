/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
public import OptimizationDynamics.Foundations.MeasureTheory.Function.StronglyMeasurable.Caratheodory -- shake: keep

/-! # Open-loop policies and control-to-state operators

Open-loop measurable control policies on `[a, b]` and the associated Carathéodory–Lipschitz
control-to-state solution operators for finite- and infinite-dimensional Banach state spaces.

## Main results
- `OptimizationDynamics.OptimalControl.existsUnique_controlToState`: unique continuous
  Carathéodory integral trajectory for every admissible open-loop control policy.
- `OptimizationDynamics.OptimalControl.controlToState_norm_sub_le`: Gronwall stability of the
  control-to-state operator with respect to initial states and control vector residuals.
- `OptimizationDynamics.OptimalControl.openLoop_needle_admissible`: measurability,
  admissibility, and causality of needle-variation open-loop controls.
- `OptimizationDynamics.OptimalControl.controlToState_concat`: concatenation / dynamic-programming
  consistency for piecewise open-loop controls across switching times.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace OptimizationDynamics
namespace OptimalControl

section Policies

variable {U : Type*} [MeasurableSpace U]

/-- An open-loop control policy `u : ℝ → U` on `[a, b]` is measurable and takes values in the
admissible control set `U_ad t` for a.e. `t ∈ [a, b]`. -/
def IsOpenLoopAdmissible (U_ad : ℝ → Set U) (a b : ℝ) (u : ℝ → U) : Prop :=
  Measurable u ∧ ∀ᵐ t ∂volume.restrict (Icc a b), u t ∈ U_ad t

/-- Measurable switching between two open-loop controls at a measurable time set `A`. -/
def switchControl (A : Set ℝ) [DecidablePred (· ∈ A)] (u v : ℝ → U) : ℝ → U :=
  fun t ↦ if t ∈ A then v t else u t

/-- Needle-variation perturbation replacing `u` by a constant value `v` on `(t₀ - ε, t₀]`. -/
def needleControl (u : ℝ → U) (t₀ ε : ℝ) (v : U) : ℝ → U :=
  fun t ↦ if t ∈ Ioc (t₀ - ε) t₀ then v else u t

theorem isOpenLoopAdmissible_const {C : Set U} (a b : ℝ) {v : U} (hv : v ∈ C) :
    IsOpenLoopAdmissible (fun _ ↦ C) a b (fun _ ↦ v) :=
  ⟨measurable_const, Eventually.of_forall fun _ ↦ hv⟩

theorem isOpenLoopAdmissible_switch {U_ad : ℝ → Set U} {a b : ℝ}
    {A : Set ℝ} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {u v : ℝ → U} (hu : IsOpenLoopAdmissible U_ad a b u)
    (hv : IsOpenLoopAdmissible U_ad a b v) :
    IsOpenLoopAdmissible U_ad a b (switchControl A u v) := by
  refine ⟨Measurable.ite hA hv.1 hu.1, ?_⟩
  filter_upwards [hu.2, hv.2] with t htu htv
  by_cases ht : t ∈ A
  · simp [switchControl, ht, htv]
  · simp [switchControl, ht, htu]

/-- **Needle-variation admissibility and causality.** Replacing an admissible open-loop policy `u`
by `v ∈ U_ad t` on a needle interval `(t₀ - ε, t₀]` yields an admissible measurable open-loop
policy matching `u` outside `(t₀ - ε, t₀]`. -/
@[main_result, folklore]
theorem openLoop_needle_admissible {U_ad : ℝ → Set U} {a b : ℝ} {u : ℝ → U}
    (hu : IsOpenLoopAdmissible U_ad a b u) (t₀ ε : ℝ) {v : U}
    (hv : ∀ t ∈ Icc a b ∩ Ioc (t₀ - ε) t₀, v ∈ U_ad t) :
    IsOpenLoopAdmissible U_ad a b (needleControl u t₀ ε v) ∧
      ∀ t, t ∉ Ioc (t₀ - ε) t₀ → needleControl u t₀ ε v t = u t := by
  refine ⟨⟨Measurable.ite measurableSet_Ioc measurable_const hu.1, ?_⟩, fun t ht ↦ ?_⟩
  · filter_upwards [hu.2, ae_restrict_mem measurableSet_Icc] with t htu htI
    by_cases hmem : t ∈ Ioc (t₀ - ε) t₀
    · simp [needleControl, hmem, hv t ⟨htI, hmem⟩]
    · simp [needleControl, hmem, htu]
  · simp [needleControl, ht]

end Policies

section ControlledSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]

/-- A controlled Carathéodory–Lipschitz ODE system on `[a, b]` with time-dependent Lipschitz
bound `k` and zero-state integrable envelope `g` over admissible controls `U_ad`. -/
structure ControlledCaratheodorySystem (E U : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U] where
  /-- Controlled vector field `f(t, x, u)`. -/
  f : ℝ → E → U → E
  /-- Initial time. -/
  a : ℝ
  /-- Terminal time. -/
  b : ℝ
  /-- Time-dependent Lipschitz modulus in `x`. -/
  k : ℝ → ℝ
  /-- Time-dependent `L¹` envelope for `f(t, 0, u)`. -/
  g : ℝ → ℝ
  /-- Admissible control values at time `t`. -/
  admissible : ℝ → Set U
  /-- Ordered time interval. -/
  hab : a ≤ b
  /-- Integrability of the spatial Lipschitz modulus. -/
  hk_int : IntegrableOn k (Icc a b)
  /-- Nonnegativity a.e. of `k`. -/
  hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t
  /-- Integrability of the zero-state envelope. -/
  hg_int : IntegrableOn g (Icc a b)
  /-- Strong measurability of `t ↦ f t x (u t)` for fixed `x` and admissible `u`. -/
  hf_meas : ∀ x {u}, IsOpenLoopAdmissible admissible a b u →
    AEStronglyMeasurable (fun t ↦ f t x (u t)) (volume.restrict (Icc a b))
  /-- Integrable bound on `f(t, 0, u)` over `admissible t`. -/
  hf_bound : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u₀ ∈ admissible t, ‖f t 0 u₀‖ ≤ g t
  /-- Uniform spatial Lipschitz condition over `admissible t`. -/
  hf_lip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u₀ ∈ admissible t, ∀ x y,
    ‖f t x u₀ - f t y u₀‖ ≤ k t * ‖x - y‖

namespace ControlledCaratheodorySystem

/-- Construct a controlled Carathéodory system from Carathéodory regularity in `(t, u)` when `U` is
a second-countable metrizable Borel space. -/
def ofCaratheodory [PseudoMetricSpace U] [SecondCountableTopology U] [BorelSpace U]
    (f : ℝ → E → U → E) (a b : ℝ) (k g : ℝ → ℝ) (admissible : ℝ → Set U)
    (hab : a ≤ b) (hk_int : IntegrableOn k (Icc a b))
    (hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hg_int : IntegrableOn g (Icc a b))
    (hf_tmeas : ∀ x u₀, AEStronglyMeasurable (fun t ↦ f t x u₀) (volume.restrict (Icc a b)))
    (hf_ucont : ∀ x, ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (fun u₀ ↦ f t x u₀))
    (hf_bound : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u₀ ∈ admissible t, ‖f t 0 u₀‖ ≤ g t)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u₀ ∈ admissible t, ∀ x y,
      ‖f t x u₀ - f t y u₀‖ ≤ k t * ‖x - y‖) :
    ControlledCaratheodorySystem E U where
  f := f
  a := a
  b := b
  k := k
  g := g
  admissible := admissible
  hab := hab
  hk_int := hk_int
  hk_nn := hk_nn
  hg_int := hg_int
  hf_meas := fun x {_} hu ↦
    AEStronglyMeasurable.apply_of_forall_of_continuousAt
      hu.1.stronglyMeasurable.aestronglyMeasurable (hf_tmeas x)
      ((hf_ucont x).mono fun _ ht ↦ ht.continuousAt)
  hf_bound := hf_bound
  hf_lip := hf_lip

variable (S : ControlledCaratheodorySystem E U)

/-- Every admissible open-loop control induces an `L¹`-Carathéodory–Lipschitz vector field
on `[S.a, S.b]`. -/
theorem isCaratheodoryLipschitzOn {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ S.f t x (u t)) S.a S.b S.k := by
  refine ⟨S.hab, S.hk_int, S.hk_nn, fun x ↦ S.hf_meas x hu, ?_, ?_⟩
  · refine S.hg_int.mono' (S.hf_meas 0 hu) ?_
    filter_upwards [S.hf_bound, hu.2] with t hb htu
    exact hb (u t) htu
  · filter_upwards [S.hf_lip, hu.2] with t hl htu
    exact fun x y ↦ hl (u t) htu x y

section Complete

variable [CompleteSpace E]

/-- **Control-to-state operator.** For an initial condition `x₀ : E` and an admissible open-loop
control `u`, returns the unique Carathéodory solution `x : ℝ → E` on `[S.a, S.b]`. -/
def state (x₀ : E) {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) : ℝ → E :=
  (S.isCaratheodoryLipschitzOn hu).forwardSol x₀

theorem state_initial (x₀ : E) {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) :
    S.state x₀ hu S.a = x₀ :=
  (S.isCaratheodoryLipschitzOn hu).forwardSol_initial x₀

theorem continuousOn_state (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) :
    ContinuousOn (S.state x₀ hu) (Icc S.a S.b) :=
  (S.isCaratheodoryLipschitzOn hu).continuousOn_forwardSol x₀

theorem state_eq_add_intervalIntegral (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) {t : ℝ} (ht : t ∈ Icc S.a S.b) :
    S.state x₀ hu t = x₀ + ∫ s in S.a..t, S.f s (S.state x₀ hu s) (u s) :=
  (S.isCaratheodoryLipschitzOn hu).forwardSol_eq_add_intervalIntegral x₀ t ht

theorem state_absolutelyContinuousOnInterval (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) :
    AbsolutelyContinuousOnInterval (S.state x₀ hu) S.a S.b :=
  (S.isCaratheodoryLipschitzOn hu).absolutelyContinuousOnInterval_forwardSol x₀

theorem state_ae_hasDerivAt (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) :
    ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      HasDerivAt (S.state x₀ hu) (S.f t (S.state x₀ hu t) (u t)) t :=
  (S.isCaratheodoryLipschitzOn hu).forwardSol_ae_hasDerivAt x₀

theorem eqOn_state_of_ae_hasDerivAt (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) {x : ℝ → E}
    (hx : AbsolutelyContinuousOnInterval x S.a S.b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), HasDerivAt x (S.f t (x t) (u t)) t)
    (ha : x S.a = x₀) :
    EqOn x (S.state x₀ hu) (Icc S.a S.b) :=
  (S.isCaratheodoryLipschitzOn hu).eqOn_forwardSol_of_ae_hasDerivAt hx hd ha

/-- **Unique existence of the control-to-state map.** Given any initial state `x₀` and any
admissible open-loop policy `u`, there is a unique continuous trajectory on `[S.a, S.b]` solving
the integral equation `x t = x₀ + ∫ s in a..t, f s (x s) (u s)`. -/
@[main_result, folklore]
theorem existsUnique_controlToState (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) :
    ∃! x : C(Icc S.a S.b, E), ∀ t : Icc S.a S.b,
      x t = x₀ + ∫ s in S.a..(t : ℝ), S.f s (IccExtend S.hab x s) (u s) :=
  (S.isCaratheodoryLipschitzOn hu).existsUnique_forward_solution x₀

/-- **Gronwall stability of the control-to-state operator.** The state difference between two
admissible initial-state/control pairs `(x₀, u)` and `(y₀, v)` is bounded exponentially by the
initial discrepancy plus the integrated control-field residual along `S.state y₀ hv`. -/
@[main_result, folklore]
theorem controlToState_norm_sub_le (x₀ y₀ : E) {u v : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hv : IsOpenLoopAdmissible S.admissible S.a S.b v) {t : ℝ} (ht : t ∈ Icc S.a S.b) :
    ‖S.state x₀ hu t - S.state y₀ hv t‖ ≤
      (‖x₀ - y₀‖ +
        ∫ s in S.a..t, ‖S.f s (S.state y₀ hv s) (u s) - S.f s (S.state y₀ hv s) (v s)‖) *
        Real.exp (∫ s in S.a..t, S.k s) := by
  have hfu := S.isCaratheodoryLipschitzOn hu
  have hfv := S.isCaratheodoryLipschitzOn hv
  have hint : IntegrableOn (fun s ↦ S.f s (S.state y₀ hv s) (v s)) (Icc S.a S.b) :=
    hfv.integrableOn_comp (S.continuousOn_state y₀ hv)
  simpa only [S.state_initial x₀ hu, S.state_initial y₀ hv] using
    ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₁ := fun t x ↦ S.f t x (u t)) (f₂ := fun t x ↦ S.f t x (v t))
      hfu (S.continuousOn_state x₀ hu)
      (S.continuousOn_state y₀ hv) hint
      (fun r hr ↦ by
        rw [S.state_initial x₀ hu]
        exact S.state_eq_add_intervalIntegral x₀ hu hr)
      (fun r hr ↦ by
        rw [S.state_initial y₀ hv]
        exact S.state_eq_add_intervalIntegral y₀ hv hr)
      t ht

/-- **Joint Lipschitz continuity of the control-to-state map in initial state and `L¹` control.**
If `‖f t x u₁ - f t x u₂‖ ≤ L_u t * dist u₁ u₂`, then the control-to-state map is Lipschitz with
respect to `‖x₀ - y₀‖ + ∫ a..t L_u * dist (u s) (v s)`. -/
theorem controlToState_lipschitz_in_control [PseudoMetricSpace U]
    {L_u : ℝ → ℝ}
    (hL_lip : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ u₁ ∈ S.admissible t, ∀ u₂ ∈ S.admissible t, ∀ x,
        ‖S.f t x u₁ - S.f t x u₂‖ ≤ L_u t * dist u₁ u₂)
    (x₀ y₀ : E) {u v : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hv : IsOpenLoopAdmissible S.admissible S.a S.b v)
    (hdist_int : IntegrableOn (fun s ↦ L_u s * dist (u s) (v s)) (Icc S.a S.b))
    {t : ℝ} (ht : t ∈ Icc S.a S.b) :
    ‖S.state x₀ hu t - S.state y₀ hv t‖ ≤
      (‖x₀ - y₀‖ + ∫ s in S.a..t, L_u s * dist (u s) (v s)) *
        Real.exp (∫ s in S.a..t, S.k s) := by
  have hbase := S.controlToState_norm_sub_le x₀ y₀ hu hv ht
  have hfu := S.isCaratheodoryLipschitzOn hu
  have hfv := S.isCaratheodoryLipschitzOn hv
  have hres_int : IntegrableOn
      (fun s ↦ ‖S.f s (S.state y₀ hv s) (u s) - S.f s (S.state y₀ hv s) (v s)‖)
      (Icc S.a S.b) :=
    ((hfu.integrableOn_comp (S.continuousOn_state y₀ hv)).sub
      (hfv.integrableOn_comp (S.continuousOn_state y₀ hv))).norm
  have hle_int :
      (∫ s in S.a..t, ‖S.f s (S.state y₀ hv s) (u s) - S.f s (S.state y₀ hv s) (v s)‖) ≤
        ∫ s in S.a..t, L_u s * dist (u s) (v s) := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 ?_ ?_ ?_
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hres_int.mono_set (Icc_subset_Icc_right ht.2))
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hdist_int.mono_set (Icc_subset_Icc_right ht.2))
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hL_lip,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hu.2,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hv.2]
        with s hL hsu hsv
      exact hL (u s) hsu (v s) hsv (S.state y₀ hv s)
  have hexp : 0 ≤ Real.exp (∫ s in S.a..t, S.k s) := (Real.exp_pos _).le
  exact hbase.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hle_int) hexp)

/-- Causality before a needle perturbation: on `[S.a, t₀ - ε]`, the perturbed trajectory agrees
with the unperturbed trajectory. -/
theorem controlToState_needle_eqOn_before (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) (t₀ ε : ℝ) {v : U}
    (hv : ∀ t ∈ Icc S.a S.b ∩ Ioc (t₀ - ε) t₀, v ∈ S.admissible t)
    (hne : IsOpenLoopAdmissible S.admissible S.a S.b (needleControl u t₀ ε v)) :
    EqOn (S.state x₀ hne) (S.state x₀ hu) (Icc S.a (min S.b (t₀ - ε))) := by
  intro t ht
  have ht_ab : t ∈ Icc S.a S.b := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hbound := S.controlToState_norm_sub_le x₀ x₀ hne hu ht_ab
  have hzero_int :
      (∫ s in S.a..t, ‖S.f s (S.state x₀ hu s) (needleControl u t₀ ε v s) -
        S.f s (S.state x₀ hu s) (u s)‖) = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ ?_)
    have hs_mem : s ∈ Ioc S.a t := uIoc_of_le ht.1 ▸ hs
    have hs_not : s ∉ Ioc (t₀ - ε) t₀ := by
      intro hmem
      have : s ≤ t₀ - ε := hs_mem.2.trans (ht.2.trans (min_le_right _ _))
      linarith [hmem.1]
    rw [(openLoop_needle_admissible hu t₀ ε hv).2 s hs_not, sub_self, norm_zero]
  rw [sub_self, norm_zero, hzero_int, add_zero, zero_mul, norm_le_zero_iff] at hbound
  exact sub_eq_zero.mp hbound

/-- **Concatenation consistency for open-loop control switching.** Switching from `u` to `v` at
`τ ∈ [S.a, S.b]` leaves the trajectory equal to `S.state x₀ hu` on `[S.a, τ]` and matches the
restarted integral evolution on `[τ, S.b]`. -/
@[main_result, folklore]
theorem controlToState_concat (x₀ : E) {τ : ℝ} (hτ : τ ∈ Icc S.a S.b)
    {u v : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hv : IsOpenLoopAdmissible S.admissible S.a S.b v) :
    let w := switchControl (Ioc τ S.b) u v
    have hw : IsOpenLoopAdmissible S.admissible S.a S.b w :=
      isOpenLoopAdmissible_switch measurableSet_Ioc hu hv
    EqOn (S.state x₀ hw) (S.state x₀ hu) (Icc S.a τ) ∧
      ∀ t ∈ Icc τ S.b,
        S.state x₀ hw t = S.state x₀ hu τ + ∫ s in τ..t, S.f s (S.state x₀ hw s) (v s) := by
  intro w hw
  have hfw := S.isCaratheodoryLipschitzOn hw
  have hfu := S.isCaratheodoryLipschitzOn hu
  have hleft : EqOn (S.state x₀ hw) (S.state x₀ hu) (Icc S.a τ) := by
    intro t ht
    have htab : t ∈ Icc S.a S.b := ⟨ht.1, ht.2.trans hτ.2⟩
    have hb := S.controlToState_norm_sub_le x₀ x₀ hw hu htab
    have hz :
        (∫ s in S.a..t, ‖S.f s (S.state x₀ hu s) (w s) - S.f s (S.state x₀ hu s) (u s)‖) = 0 := by
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ ?_)
      have hsr : s ∈ Ioc S.a t := uIoc_of_le ht.1 ▸ hs
      have hnot : s ∉ Ioc τ S.b := fun hm ↦ by linarith [hm.1, hsr.2, ht.2]
      simp [w, switchControl, hnot]
    rw [sub_self, norm_zero, hz, add_zero, zero_mul, norm_le_zero_iff] at hb
    exact sub_eq_zero.mp hb
  refine ⟨hleft, fun t ht ↦ ?_⟩
  have htb : t ∈ Icc S.a S.b := ⟨hτ.1.trans ht.1, ht.2⟩
  have h_all := hfw.integrableOn_comp (S.continuousOn_state x₀ hw)
  have h1 := S.state_eq_add_intervalIntegral x₀ hw hτ
  have h2 := S.state_eq_add_intervalIntegral x₀ hw htb
  have hsplit : (∫ s in S.a..t, S.f s (S.state x₀ hw s) (w s)) =
      (∫ s in S.a..τ, S.f s (S.state x₀ hw s) (w s)) +
        ∫ s in τ..t, S.f s (S.state x₀ hw s) (w s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (h_all.mono_set (Icc_subset_Icc_right hτ.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (h_all.mono_set (Icc_subset_Icc hτ.1 ht.2)))).symm
  have htail : (∫ s in τ..t, S.f s (S.state x₀ hw s) (w s)) =
      ∫ s in τ..t, S.f s (S.state x₀ hw s) (v s) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    have hsr : s ∈ Ioc τ t := uIoc_of_le ht.1 ▸ hs
    have hmem : s ∈ Ioc τ S.b := ⟨hsr.1, hsr.2.trans ht.2⟩
    simp [w, switchControl, hmem]
  have hτeq : S.state x₀ hw τ = S.state x₀ hu τ := hleft ⟨hτ.1, le_rfl⟩
  rw [h2, hsplit, ← add_assoc, ← h1, hτeq, htail]

end Complete

end ControlledCaratheodorySystem

end ControlledSystem

section Bolza

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-horizon Bolza objective combining terminal Mayer cost `Φ (x b)` and running
Lagrange cost `∫ t in a..b, L t (x t) (u t)`. -/
def bolzaCost (L : ℝ → E → U → ℝ) (Φ : E → ℝ) (a b : ℝ) (x : ℝ → E) (u : ℝ → U) : ℝ :=
  Φ (x b) + ∫ t in a..b, L t (x t) (u t)

/-- Reduced Bolza objective evaluated along the control-to-state trajectory. -/
def reducedBolzaCost [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    (x₀ : E) {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) : ℝ :=
  bolzaCost L Φ S.a S.b (S.state x₀ hu) u

end Bolza

end OptimalControl
end OptimizationDynamics
