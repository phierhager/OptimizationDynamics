/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
public import OptimizationDynamics.OptimalControl.OpenLoop
public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.Foundations.Analysis.ODE.ForwardInvariance

/-! # Continuous-time feedback policies in optimal control

State-feedback control laws `π : ℝ → E → U` for controlled Carathéodory–Lipschitz systems on
arbitrary complete real Banach and Hilbert spaces, upgrading roadmap item **13.07** beyond
discrete finite-horizon feedback laws:

## Main results
- `OptimizationDynamics.OptimalControl.feedback_closed_loop_exists_unique`: unique continuous
  closed-loop trajectory for every admissible feedback law on an arbitrary complete real Banach
  space.
- `OptimizationDynamics.OptimalControl.feedback_closed_loop_stability`: Grönwall stability of
  closed-loop trajectories with respect to initial states and feedback vector-field residuals.
- `OptimizationDynamics.OptimalControl.feedback_open_loop_realization`: every admissible feedback
  law generates an admissible open-loop control `u_π t = π t (x_π t)` realizing the identical
  state trajectory on `[S.a, S.b]`.
- `OptimizationDynamics.OptimalControl.feedback_dpp_semigroup`: dynamic-programming flow/semigroup
  consistency of closed-loop trajectories across any intermediate time `s ∈ [S.a, S.b]`.
- `OptimizationDynamics.OptimalControl.feedback_state_constraint_invariance_hilbert`: Bouligand
  contingent-cone state-constraint invariance for closed-loop feedback on arbitrary real Hilbert
  spaces.
- `OptimizationDynamics.OptimalControl.feedback_state_constraint_invariance_barrier`: nonsmooth
  Clarke barrier state-constraint invariance for closed-loop feedback on arbitrary real Banach
  spaces.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set OptimizationDynamics.VariationalAnalysis
open scoped Topology

namespace OptimizationDynamics.OptimalControl

section FeedbackDefs

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]

/-- A state-feedback policy `π : ℝ → E → U` is admissible for `S` with closed-loop Lipschitz
modulus `k_π` if composing `π` with any continuous trajectory yields a measurable control, `π`
maps into `S.admissible t` a.e. on `[S.a, S.b]`, and the closed-loop field `(t, x) ↦ S.f t x (π t
x)` is `L¹`-Carathéodory–Lipschitz on `[S.a, S.b]` with modulus `k_π`. -/
structure IsFeedbackAdmissible (S : ControlledCaratheodorySystem E U)
    (k_π : ℝ → ℝ) (π : ℝ → E → U) : Prop where
  /-- Composing the feedback law with any continuous curve produces a measurable control. -/
  measurable_comp : ∀ {x : ℝ → E}, ContinuousOn x (Icc S.a S.b) →
    Measurable (fun t ↦ π t (x t))
  /-- Feedback values lie in the admissible control set a.e. on `[S.a, S.b]`. -/
  mem_admissible : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ x : E, π t x ∈ S.admissible t
  /-- The induced closed-loop vector field is `L¹`-Carathéodory–Lipschitz on `[S.a, S.b]`. -/
  caratheodory : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ S.f t x (π t x)) S.a S.b k_π

/-- Every admissible open-loop control `u` defines a state-independent admissible feedback policy
`(t, _) ↦ u t` with the system's own Lipschitz modulus `S.k`. -/
theorem IsOpenLoopAdmissible.isFeedbackAdmissible
    (S : ControlledCaratheodorySystem E U) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) :
    IsFeedbackAdmissible S S.k (fun t _ ↦ u t) where
  measurable_comp _ := hu.1
  mem_admissible := hu.2.mono fun _ ht _ ↦ ht
  caratheodory := S.isCaratheodoryLipschitzOn hu

/-- A constant admissible control `v` defines a stationary admissible feedback policy. -/
theorem isFeedbackAdmissible_const
    (S : ControlledCaratheodorySystem E U) {v : U}
    (hv : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), v ∈ S.admissible t) :
    IsFeedbackAdmissible S S.k (fun _ _ ↦ v) :=
  IsOpenLoopAdmissible.isFeedbackAdmissible S ⟨measurable_const, hv⟩

section Complete

variable [CompleteSpace E]

/-- Closed-loop state trajectory induced by an admissible feedback policy `π` from `x₀`. -/
def feedbackClosedLoopState (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π)
    (x₀ : E) : ℝ → E :=
  hπ.caratheodory.forwardSol x₀

theorem closedLoopState_initial (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π) (x₀ : E) :
    feedbackClosedLoopState S hπ x₀ S.a = x₀ :=
  hπ.caratheodory.forwardSol_initial x₀

theorem continuousOn_closedLoopState (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π) (x₀ : E) :
    ContinuousOn (feedbackClosedLoopState S hπ x₀) (Icc S.a S.b) :=
  hπ.caratheodory.continuousOn_forwardSol x₀

theorem closedLoopState_eq_add_intervalIntegral (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π) (x₀ : E)
    {t : ℝ} (ht : t ∈ Icc S.a S.b) :
    feedbackClosedLoopState S hπ x₀ t =
      x₀ + ∫ s in S.a..t,
        S.f s (feedbackClosedLoopState S hπ x₀ s) (π s (feedbackClosedLoopState S hπ x₀ s)) :=
  hπ.caratheodory.forwardSol_eq_add_intervalIntegral x₀ t ht

theorem closedLoopState_absolutelyContinuousOnInterval (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π) (x₀ : E) :
    AbsolutelyContinuousOnInterval (feedbackClosedLoopState S hπ x₀) S.a S.b :=
  hπ.caratheodory.absolutelyContinuousOnInterval_forwardSol x₀

theorem closedLoopState_ae_hasDerivAt (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π) (x₀ : E) :
    ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      HasDerivAt (feedbackClosedLoopState S hπ x₀)
        (S.f t (feedbackClosedLoopState S hπ x₀ t) (π t (feedbackClosedLoopState S hπ x₀ t))) t :=
  hπ.caratheodory.forwardSol_ae_hasDerivAt x₀

/-- **Unique existence of closed-loop feedback trajectories.** For any admissible feedback policy
`π` on a controlled Carathéodory system over an arbitrary complete real Banach space `E`, every
initial state `x₀ : E` generates a unique continuous closed-loop trajectory on `[S.a, S.b]`. -/
@[main_result, folklore]
theorem feedback_closed_loop_exists_unique (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π) (x₀ : E) :
    ∃! x : C(Icc S.a S.b, E), ∀ t : Icc S.a S.b,
      x t = x₀ + ∫ s in S.a..(t : ℝ),
        S.f s (IccExtend S.hab x s) (π s (IccExtend S.hab x s)) :=
  hπ.caratheodory.existsUnique_forward_solution x₀

/-- **Grönwall stability of closed-loop feedback trajectories.** Comparing two admissible feedback
laws `π₁, π₂` from initial states `x₀, y₀`, the trajectory separation on `[S.a, S.b]` is
bounded
by the initial error plus the integrated closed-loop vector-field residual along `x_{π₂}`, scaled
by the exponential of `∫ k_{π₁}`. -/
@[main_result, folklore]
theorem feedback_closed_loop_stability (S : ControlledCaratheodorySystem E U)
    {k₁ k₂ : ℝ → ℝ} {π₁ π₂ : ℝ → E → U}
    (hπ₁ : IsFeedbackAdmissible S k₁ π₁) (hπ₂ : IsFeedbackAdmissible S k₂ π₂)
    (x₀ y₀ : E) {t : ℝ} (ht : t ∈ Icc S.a S.b) :
    ‖feedbackClosedLoopState S hπ₁ x₀ t - feedbackClosedLoopState S hπ₂ y₀ t‖ ≤
      (‖x₀ - y₀‖ + ∫ s in S.a..t,
          ‖S.f s (feedbackClosedLoopState S hπ₂ y₀ s) (π₁ s (feedbackClosedLoopState S hπ₂ y₀ s)) -
            S.f s (feedbackClosedLoopState S hπ₂ y₀ s)
              (π₂ s (feedbackClosedLoopState S hπ₂ y₀ s))‖) *
        Real.exp (∫ s in S.a..t, k₁ s) := by
  have hint : IntegrableOn
      (fun s ↦ S.f s (feedbackClosedLoopState S hπ₂ y₀ s)
        (π₂ s (feedbackClosedLoopState S hπ₂ y₀ s)))
      (Icc S.a S.b) :=
    hπ₂.caratheodory.integrableOn_comp (continuousOn_closedLoopState S hπ₂ y₀)
  simpa only [closedLoopState_initial] using
    ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₁ := fun s x ↦ S.f s x (π₁ s x)) (f₂ := fun s x ↦ S.f s x (π₂ s x))
      hπ₁.caratheodory (continuousOn_closedLoopState S hπ₁ x₀)
      (continuousOn_closedLoopState S hπ₂ y₀) hint
      (fun r hr ↦ by
        rw [closedLoopState_initial]
        exact closedLoopState_eq_add_intervalIntegral S hπ₁ x₀ hr)
      (fun r hr ↦ by
        rw [closedLoopState_initial]
        exact closedLoopState_eq_add_intervalIntegral S hπ₂ y₀ hr)
      t ht

/-- Open-loop control realization `t ↦ π t (x_π t)` induced by an admissible feedback law. -/
def feedbackControlRealization (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π)
    (x₀ : E) : ℝ → U :=
  fun t ↦ π t (feedbackClosedLoopState S hπ x₀ t)

/-- **Open-loop realization of admissible feedback policies.** Evaluating an admissible feedback
law `π` along its closed-loop trajectory `x_π` produces an admissible open-loop control `u_π`
whose control-to-state trajectory `S.state x₀ hu_π` agrees identically with `x_π` on `[S.a, S.b]`.
-/
@[main_result, folklore]
theorem feedback_open_loop_realization (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π) (x₀ : E) :
    ∃ hu : IsOpenLoopAdmissible S.admissible S.a S.b (feedbackControlRealization S hπ x₀),
      EqOn (S.state x₀ hu) (feedbackClosedLoopState S hπ x₀) (Icc S.a S.b) := by
  have hu : IsOpenLoopAdmissible S.admissible S.a S.b (feedbackControlRealization S hπ x₀) := by
    refine ⟨hπ.measurable_comp (continuousOn_closedLoopState S hπ x₀), ?_⟩
    exact hπ.mem_admissible.mono fun t ht ↦ ht (feedbackClosedLoopState S hπ x₀ t)
  refine ⟨hu, ?_⟩
  exact (S.eqOn_state_of_ae_hasDerivAt x₀ hu
    (closedLoopState_absolutelyContinuousOnInterval S hπ x₀)
    (closedLoopState_ae_hasDerivAt S hπ x₀)
    (closedLoopState_initial S hπ x₀)).symm

/-- **Dynamic-programming flow / semigroup consistency of closed-loop feedback.** For any
intermediate time `s ∈ [S.a, S.b]`, the unique closed-loop trajectory started at `x₀` at `S.a`
satisfies the restarted integral equation from `x_π s` on `[s, S.b]`, and hence agrees on
`[s, S.b]` with any absolutely continuous closed-loop solution initialized at `x_π s`.
Adapted from [bellman1957] (differs from the discrete-time optimality-equation statement by
establishing continuous-time Carathéodory flow consistency on arbitrary real Banach spaces). -/
@[main_result, cite bellman1957 "Continuous-time feedback semigroup consistency"
  (relation := adapted)]
theorem feedback_dpp_semigroup (S : ControlledCaratheodorySystem E U)
    {k_π : ℝ → ℝ} {π : ℝ → E → U} (hπ : IsFeedbackAdmissible S k_π π)
    (x₀ : E) {s : ℝ} (hs : s ∈ Icc S.a S.b)
    {y : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y s S.b)
    (hy_der : ∀ᵐ r ∂volume.restrict (Icc s S.b),
      HasDerivAt y (S.f r (y r) (π r (y r))) r)
    (hy_init : y s = feedbackClosedLoopState S hπ x₀ s) :
    EqOn y (feedbackClosedLoopState S hπ x₀) (Icc s S.b) := by
  have hsub : Icc s S.b ⊆ Icc S.a S.b := Icc_subset_Icc_left hs.1
  have hcar_sub : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ S.f t x (π t x)) s S.b k_π :=
    ⟨hs.2,
      hπ.caratheodory.2.1.mono_set hsub,
      ae_restrict_of_ae_restrict_of_subset hsub hπ.caratheodory.2.2.1,
      fun x ↦ (hπ.caratheodory.2.2.2.1 x).mono_measure (Measure.restrict_mono hsub le_rfl),
      hπ.caratheodory.2.2.2.2.1.mono_set hsub,
      ae_restrict_of_ae_restrict_of_subset hsub hπ.caratheodory.2.2.2.2.2⟩
  have hx_ac : AbsolutelyContinuousOnInterval (feedbackClosedLoopState S hπ x₀) s S.b :=
    (closedLoopState_absolutelyContinuousOnInterval S hπ x₀).mono (by
      rw [uIcc_of_le hs.2, uIcc_of_le S.hab]; exact hsub)
  have hx_der : ∀ᵐ r ∂volume.restrict (Icc s S.b),
      HasDerivAt (feedbackClosedLoopState S hπ x₀)
        (S.f r (feedbackClosedLoopState S hπ x₀ r) (π r (feedbackClosedLoopState S hπ x₀ r))) r :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1)
      (closedLoopState_ae_hasDerivAt S hπ x₀)
  exact (hcar_sub.eqOn_forwardSol_of_ae_hasDerivAt hy_ac hy_der hy_init).trans
    (hcar_sub.eqOn_forwardSol_of_ae_hasDerivAt hx_ac hx_der rfl).symm

/-- **State-constraint invariance for closed-loop feedback on arbitrary Hilbert spaces.** Let `K`
be any closed subset of a real Hilbert space `H` (no convexity, boundedness, or finite dimension).
If `S.f t p (π t p) ∈ posTangentConeAt K p` holds a.e. on `[S.a, S.b]` for every `p ∈ K`, then
the closed-loop trajectory from any `x₀ ∈ K` remains in `K` on `[S.a, S.b]`.
Adapted from [clarke1998] (differs from the autonomous ODE statement by treating nonautonomous
closed-loop feedback Carathéodory systems on arbitrary real Hilbert spaces). -/
@[main_result, cite clarke1998 "Closed-loop contingent invariance on Hilbert spaces"
  (relation := adapted)]
theorem feedback_state_constraint_invariance_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ControlledCaratheodorySystem H U) {k_π : ℝ → ℝ} {π : ℝ → H → U}
    (hπ : IsFeedbackAdmissible S k_π π) {K : Set H} (hK : IsClosed K)
    {x₀ : H} (hx₀ : x₀ ∈ K)
    (htan : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ p ∈ K, S.f t p (π t p) ∈ posTangentConeAt K p) :
    ∀ t ∈ Icc S.a S.b, feedbackClosedLoopState S hπ x₀ t ∈ K := by
  have hk_int : IntervalIntegrable k_π volume S.a S.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hπ.caratheodory.2.1
  refine ODE.mem_closed_of_ac_ae_tangent_lipschitz_hilbert hK S.hab
    (closedLoopState_absolutelyContinuousOnInterval S hπ x₀) hk_int hπ.caratheodory.2.2.1
    (by simpa only [closedLoopState_initial] using hx₀) ?_
  filter_upwards [closedLoopState_ae_hasDerivAt S hπ x₀, htan, hπ.caratheodory.2.2.2.2.2]
    with t hder ht hlip
  refine ⟨S.f t (feedbackClosedLoopState S hπ x₀ t) (π t (feedbackClosedLoopState S hπ x₀ t)), hder,
    fun p hp ↦ ⟨S.f t p (π t p), ht p hp, ?_⟩⟩
  exact hlip (feedbackClosedLoopState S hπ x₀ t) p

/-- **Nonsmooth Clarke barrier invariance for closed-loop feedback on arbitrary Banach spaces.**
Let `h : E → ℝ` be a locally Lipschitz barrier and `m : ℝ → ℝ` be interval-integrable on
`[S.a, S.b]`. If `clarkeDirDeriv h x (S.f t x (π t x)) ≤ m t * h x` holds a.e. on `[S.a, S.b]`
whenever `0 < h x`, then the sublevel set `{x | h x ≤ 0}` is forward invariant under the
closed-loop feedback flow.
Adapted from [clarke1998] (differs from the autonomous ODE barrier theorem by treating
nonautonomous closed-loop feedback Carathéodory systems on arbitrary real Banach spaces). -/
@[main_result, cite clarke1998 "Closed-loop Clarke barrier invariance on Banach spaces"
  (relation := adapted)]
theorem feedback_state_constraint_invariance_barrier
    (S : ControlledCaratheodorySystem E U) {k_π : ℝ → ℝ} {π : ℝ → E → U}
    (hπ : IsFeedbackAdmissible S k_π π) {h : E → ℝ} (hh_loc : LocallyLipschitz h)
    {m : ℝ → ℝ} (hm : IntervalIntegrable m volume S.a S.b)
    {x₀ : E} (hx₀ : h x₀ ≤ 0)
    (hbar : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ x, 0 < h x →
      clarkeDirDeriv h x (S.f t x (π t x)) ≤ ((m t * h x : ℝ) : EReal)) :
    ∀ t ∈ Icc S.a S.b, h (feedbackClosedLoopState S hπ x₀ t) ≤ 0 := by
  refine ODE.sublevel_invariant_of_clarke_barrier S.hab hh_loc
    (closedLoopState_absolutelyContinuousOnInterval S hπ x₀) hm
    (by simpa only [closedLoopState_initial] using hx₀) ?_
  filter_upwards [closedLoopState_ae_hasDerivAt S hπ x₀, hbar] with t hder ht
  exact ⟨S.f t (feedbackClosedLoopState S hπ x₀ t) (π t (feedbackClosedLoopState S hπ x₀ t)),
    hder, ht (feedbackClosedLoopState S hπ x₀ t)⟩

end Complete

end FeedbackDefs

end OptimizationDynamics.OptimalControl
