/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.OpenLoop
import OptimizationDynamics.Meta.Provenance

/-!
# Nonanticipative Strategies in Continuous and Discrete Optimal Control

This module formalizes roadmap item **13.08** (nonanticipative / causal strategies):

* `IsNonanticipative` and `IsNonanticipativeOn`: continuous-time Elliott–Kalton causality of
  strategy mappings `α : (ℝ → W) → (ℝ → U)` over `[a, b]`, requiring admissible open-loop outputs
  and almost-everywhere (or pointwise `EqOn`) agreement on `[a, t]` whenever inputs agree on
  `[a, t]`.
* `nonanticipative_state_causality`: causal trajectory preservation for controlled Carathéodory
  systems driven by a nonanticipative strategy.
* `feedback_induces_nonanticipative`: any Carathéodory closed-loop feedback law `π : ℝ → E → U`
  generates a canonical nonanticipative strategy `w ↦ (t ↦ π t (x_π w t))`.
* `DiscreteNonanticipative`, `DiscreteStrictlyCausal`, `discrete_causal_play_existsUnique`, and
  `discreteGame_lower_le_upper`: unique causal play realization and Elliott–Kalton minimax value
  ordering `lower ≤ upper` in discrete finite-horizon control games.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology

namespace OptimizationDynamics.OptimalControl

section ContinuousNonanticipative

variable {E U W : Type*}

/-- Continuous-time Elliott–Kalton nonanticipative strategy: `α` maps every admissible opponent
control `w ∈ W_ad` to an admissible control `α w ∈ U_ad` on `[a, b]`, and if `w₁ = w₂`
a.e. on `[a, t]`, then `α w₁ = α w₂` a.e. on `[a, t]`. -/
def IsNonanticipative [MeasurableSpace U] [MeasurableSpace W]
    (U_ad : ℝ → Set U) (W_ad : ℝ → Set W) (a b : ℝ) (α : (ℝ → W) → (ℝ → U)) : Prop :=
  (∀ {w : ℝ → W}, IsOpenLoopAdmissible W_ad a b w → IsOpenLoopAdmissible U_ad a b (α w)) ∧
  (∀ {w₁ w₂ : ℝ → W}, IsOpenLoopAdmissible W_ad a b w₁ → IsOpenLoopAdmissible W_ad a b w₂ →
    ∀ t ∈ Icc a b, w₁ =ᵐ[volume.restrict (Icc a t)] w₂ →
      α w₁ =ᵐ[volume.restrict (Icc a t)] α w₂)

/-- Pointwise (`EqOn`) nonanticipativity on `[a, b]`: if `EqOn w₁ w₂ (Icc a t)`, then
`EqOn (α w₁) (α w₂) (Icc a t)`. -/
def IsNonanticipativeOn [MeasurableSpace U] [MeasurableSpace W]
    (U_ad : ℝ → Set U) (W_ad : ℝ → Set W) (a b : ℝ) (α : (ℝ → W) → (ℝ → U)) : Prop :=
  (∀ {w : ℝ → W}, IsOpenLoopAdmissible W_ad a b w → IsOpenLoopAdmissible U_ad a b (α w)) ∧
  (∀ {w₁ w₂ : ℝ → W}, IsOpenLoopAdmissible W_ad a b w₁ → IsOpenLoopAdmissible W_ad a b w₂ →
    ∀ t ∈ Icc a b, EqOn w₁ w₂ (Icc a t) → EqOn (α w₁) (α w₂) (Icc a t))

/-- Pointwise `EqOn` nonanticipativity implies a.e. Elliott–Kalton nonanticipativity. -/
theorem IsNonanticipativeOn.isNonanticipative [MeasurableSpace U] [MeasurableSpace W]
    {U_ad : ℝ → Set U} {W_ad : ℝ → Set W} {a b : ℝ} {α : (ℝ → W) → (ℝ → U)}
    (hα : IsNonanticipativeOn U_ad W_ad a b α)
    (huniq : ∀ {w₁ w₂ : ℝ → W},
      IsOpenLoopAdmissible W_ad a b w₁ → IsOpenLoopAdmissible W_ad a b w₂ →
      ∀ t ∈ Icc a b, w₁ =ᵐ[volume.restrict (Icc a t)] w₂ →
        α w₁ =ᵐ[volume.restrict (Icc a t)] α w₂) :
    IsNonanticipative U_ad W_ad a b α :=
  ⟨hα.1, huniq⟩

/-- **13.08 State Causality under Nonanticipative Strategies.**
Given a coupled Carathéodory plant `f(t, x, u, w)` (encoded via a family of admissible controls
`u, w`), if a strategy `α` is nonanticipative on `[a, b]` and two opponent controls `w₁, w₂`
agree a.e. on `[a, t]`, then the corresponding closed-loop trajectories starting at `x₀` agree
identically on `[a, t]`. -/
@[main_result, folklore]
theorem nonanticipative_state_causality
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace U] [MeasurableSpace W]
    (S : ControlledCaratheodorySystem E (U × W))
    {U_ad : ℝ → Set U} {W_ad : ℝ → Set W}
    (hprod : ∀ s, S.admissible s = U_ad s ×ˢ W_ad s)
    {α : (ℝ → W) → (ℝ → U)} (hα : IsNonanticipative U_ad W_ad S.a S.b α)
    (x₀ : E) {w₁ w₂ : ℝ → W}
    (hw₁ : IsOpenLoopAdmissible W_ad S.a S.b w₁)
    (hw₂ : IsOpenLoopAdmissible W_ad S.a S.b w₂)
    (t : ℝ) (ht : t ∈ Icc S.a S.b) (heq : w₁ =ᵐ[volume.restrict (Icc S.a t)] w₂) :
    let hpair₁ : IsOpenLoopAdmissible S.admissible S.a S.b (fun s ↦ (α w₁ s, w₁ s)) := by
      have h1 := hα.1 hw₁
      refine ⟨h1.1.prodMk hw₁.1, ?_⟩
      filter_upwards [h1.2, hw₁.2] with s hs1 hs2
      rw [hprod s]; exact ⟨hs1, hs2⟩
    let hpair₂ : IsOpenLoopAdmissible S.admissible S.a S.b (fun s ↦ (α w₂ s, w₂ s)) := by
      have h2 := hα.1 hw₂
      refine ⟨h2.1.prodMk hw₂.1, ?_⟩
      filter_upwards [h2.2, hw₂.2] with s hs1 hs2
      rw [hprod s]; exact ⟨hs1, hs2⟩
    EqOn (S.state x₀ hpair₁) (S.state x₀ hpair₂) (Icc S.a t) := by
  intro hpair₁ hpair₂ τ hτ
  have hτ_ab : τ ∈ Icc S.a S.b := ⟨hτ.1, hτ.2.trans ht.2⟩
  have heq_τ : w₁ =ᵐ[volume.restrict (Icc S.a τ)] w₂ :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) heq
  have hα_τ : α w₁ =ᵐ[volume.restrict (Icc S.a τ)] α w₂ := hα.2 hw₁ hw₂ τ hτ_ab heq_τ
  have hbound := S.controlToState_norm_sub_le x₀ x₀ hpair₁ hpair₂ hτ_ab
  have hzero :
      (∫ s in S.a..τ, ‖S.f s (S.state x₀ hpair₂ s) (α w₁ s, w₁ s) -
        S.f s (S.state x₀ hpair₂ s) (α w₂ s, w₂ s)‖) = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hsub : Ioc S.a τ ⊆ Icc S.a τ := Ioc_subset_Icc_self
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp hα_τ
    have h2 := (ae_restrict_iff' measurableSet_Icc).mp heq_τ
    filter_upwards [h1, h2] with s hs1 hs2 hs_u
    have hs_icc : s ∈ Icc S.a τ := hsub (uIoc_of_le hτ.1 ▸ hs_u)
    rw [hs1 hs_icc, hs2 hs_icc, sub_self, norm_zero]
  rw [sub_self, norm_zero, hzero, add_zero, zero_mul, norm_le_zero_iff] at hbound
  exact sub_eq_zero.mp hbound

/-- **13.08 Closed-loop Feedback Realizes a Nonanticipative Strategy.**
Given a state-feedback law `π : ℝ → E → U` coupled to a Carathéodory plant `f(t, x, u, w)` whose
closed-loop vector field `(t, x) ↦ f t x (π t x) (w t)` is `L¹`-Carathéodory–Lipschitz for every
admissible disturbance `w`, mapping `w ↦ (t ↦ π t (x_π w t))` defines an Elliott–Kalton
nonanticipative strategy. -/
def feedbackStrategy
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace W]
    (f : ℝ → E → U → W → E) (a b : ℝ) (W_ad : ℝ → Set W) (k : ℝ → ℝ)
    (π : ℝ → E → U) (x₀ : E)
    (hcar : ∀ {w : ℝ → W}, IsOpenLoopAdmissible W_ad a b w →
      ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (π t x) (w t)) a b k) :
    (ℝ → W) → (ℝ → U) :=
  letI := Classical.propDecidable
  fun w t ↦ if hw : IsOpenLoopAdmissible W_ad a b w
    then π t ((hcar hw).forwardSol x₀ t) else π t x₀

/-- **13.08 Closed-loop Feedback Realizes a Nonanticipative Strategy.**
Given a state-feedback law `π : ℝ → E → U` coupled to a Carathéodory plant `f(t, x, u, w)` whose
closed-loop vector field `(t, x) ↦ f t x (π t x) (w t)` is `L¹`-Carathéodory–Lipschitz for every
admissible disturbance `w`, `feedbackStrategy` is Elliott–Kalton nonanticipative. -/
@[main_result, folklore]
theorem feedback_induces_nonanticipative
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace U] [MeasurableSpace W]
    (f : ℝ → E → U → W → E) (a b : ℝ) (_hab : a ≤ b)
    (U_ad : ℝ → Set U) (W_ad : ℝ → Set W) (k : ℝ → ℝ)
    (π : ℝ → E → U) (x₀ : E)
    (hcar : ∀ {w : ℝ → W}, IsOpenLoopAdmissible W_ad a b w →
      ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (π t x) (w t)) a b k)
    (hπ_adm : ∀ {w : ℝ → W} (hw : IsOpenLoopAdmissible W_ad a b w),
      IsOpenLoopAdmissible U_ad a b (fun t ↦ π t ((hcar hw).forwardSol x₀ t))) :
    IsNonanticipative U_ad W_ad a b (feedbackStrategy f a b W_ad k π x₀ hcar) := by
  classical
  refine ⟨?_, fun {w₁ w₂} hw₁ hw₂ t ht heq ↦ ?_⟩
  · intro w hw
    have heq_f : feedbackStrategy f a b W_ad k π x₀ hcar w =
        (fun s ↦ π s ((hcar hw).forwardSol x₀ s)) := by
      funext s; simp only [feedbackStrategy, hw, ↓reduceDIte]
    rw [heq_f]; exact hπ_adm hw
  · have hsol_eq : ∀ τ ∈ Icc a t,
        (hcar hw₁).forwardSol x₀ τ = (hcar hw₂).forwardSol x₀ τ := by
      intro τ hτ
      have hτ_ab : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans ht.2⟩
      have h1 := hcar hw₁
      have h2 := hcar hw₂
      have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral
        (f₂ := fun r x ↦ f r x (π r x) (w₂ r)) h1
        (h1.continuousOn_forwardSol x₀) (h2.continuousOn_forwardSol x₀)
        (h2.integrableOn_comp (h2.continuousOn_forwardSol x₀))
        (fun r hr ↦ by
          rw [h1.forwardSol_initial]; exact h1.forwardSol_eq_add_intervalIntegral x₀ r hr)
        (fun r hr ↦ by
          rw [h2.forwardSol_initial]; exact h2.forwardSol_eq_add_intervalIntegral x₀ r hr)
        τ hτ_ab
      have hzero :
          (∫ r in a..τ, ‖f r (h2.forwardSol x₀ r) (π r (h2.forwardSol x₀ r)) (w₁ r) -
            f r (h2.forwardSol x₀ r) (π r (h2.forwardSol x₀ r)) (w₂ r)‖) = 0 := by
        refine intervalIntegral.integral_zero_ae ?_
        have h_ae := (ae_restrict_iff' measurableSet_Icc).mp
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) heq)
        filter_upwards [h_ae] with r hr hr_ioc
        have hr_icc : r ∈ Icc a τ := Ioc_subset_Icc_self (uIoc_of_le hτ.1 ▸ hr_ioc)
        rw [hr hr_icc, sub_self, norm_zero]
      rw [h1.forwardSol_initial, h2.forwardSol_initial, sub_self, norm_zero,
        hzero, add_zero, zero_mul, norm_le_zero_iff] at hbound
      exact sub_eq_zero.mp hbound
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    simp only [feedbackStrategy, hw₁, ↓reduceDIte, hw₂, hsol_eq τ hτ]

end ContinuousNonanticipative

section DiscreteNonanticipative

variable {U W : Type*}

/-- Discrete-time nonanticipative (causal) strategy: the move at step `t` depends only on the
opponent's move history `0, ..., t`. -/
def DiscreteNonanticipative (α : (ℕ → W) → (ℕ → U)) : Prop :=
  ∀ w₁ w₂ : ℕ → W, ∀ t : ℕ, (∀ s ≤ t, w₁ s = w₂ s) → α w₁ t = α w₂ t

/-- Discrete-time strictly causal strategy: the move at step `t` depends only on strictly earlier
opponent moves `0, ..., t - 1`. -/
def DiscreteStrictlyCausal (β : (ℕ → U) → (ℕ → W)) : Prop :=
  ∀ u₁ u₂ : ℕ → U, ∀ t : ℕ, (∀ s < t, u₁ s = u₂ s) → β u₁ t = β u₂ t

/-- Constant open-loop trajectories `fun _ ↦ u` are discrete nonanticipative strategies. -/
theorem discreteNonanticipative_const (u : ℕ → U) :
    DiscreteNonanticipative (fun _ : ℕ → W ↦ u) :=
  fun _ _ _ _ ↦ rfl

/-- Constant open-loop trajectories `fun _ ↦ w` are discrete strictly causal strategies. -/
theorem discreteStrictlyCausal_const (w : ℕ → W) :
    DiscreteStrictlyCausal (fun _ : ℕ → U ↦ w) :=
  fun _ _ _ _ ↦ rfl

/-- **13.08 Unique Causal Play Realization for Discrete Strategies.**
Given any nonanticipative strategy `α` and any strictly causal opponent strategy `β`, there
exists a unique pair of open-loop sequences `(u, w)` satisfying `u = α w` and `w = β u`. -/
@[main_result, folklore]
theorem discrete_causal_play_existsUnique
    {α : (ℕ → W) → (ℕ → U)} (hα : DiscreteNonanticipative α)
    {β : (ℕ → U) → (ℕ → W)} (hβ : DiscreteStrictlyCausal β)
    [Nonempty U] :
    ∃! p : (ℕ → U) × (ℕ → W), p.1 = α p.2 ∧ p.2 = β p.1 := by
  classical
  let play : ℕ → U × W := Nat.lt_wfRel.wf.fix fun t rec ↦
    let u_prev : ℕ → U := fun s ↦ if h : s < t then (rec s h).1 else Classical.arbitrary U
    let w_t : W := β u_prev t
    let w_cur : ℕ → W := fun s ↦ if h : s < t then (rec s h).2 else w_t
    let u_t : U := α w_cur t
    (u_t, w_t)
  let u : ℕ → U := fun t ↦ (play t).1
  let w : ℕ → W := fun t ↦ (play t).2
  have hw_eq : ∀ t, w t = β u t := by
    intro t
    have hfix : play t = _ := WellFounded.fix_eq Nat.lt_wfRel.wf _ t
    have hw_def : w t = β (fun s ↦ if h : s < t then (play s).1 else Classical.arbitrary U) t :=
      congrArg Prod.snd hfix
    rw [hw_def]
    refine hβ _ u t fun s hs ↦ ?_
    simp [u, hs]
  have hu_eq : ∀ t, u t = α w t := by
    intro t
    have hfix : play t = _ := WellFounded.fix_eq Nat.lt_wfRel.wf _ t
    have hu_def : u t = α (fun s ↦ if h : s < t then (play s).2 else
        β (fun s' ↦ if h' : s' < t then (play s').1 else Classical.arbitrary U) t) t :=
      congrArg Prod.fst hfix
    rw [hu_def]
    refine hα _ w t fun s hs ↦ ?_
    rcases lt_or_eq_of_le hs with hlt | rfl
    · simp [w, hlt]
    · simp only [lt_irrefl, ↓reduceDIte]
      rw [hw_eq s]
      exact hβ _ u s fun s' hs' ↦ by simp [u, hs']
  refine ⟨(u, w), ⟨funext hu_eq, funext hw_eq⟩, ?_⟩
  rintro ⟨u', w'⟩ ⟨hu', hw'⟩
  dsimp only at hu' hw'
  have hpair : ∀ t, (u' t, w' t) = (u t, w t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have hw'_t : w' t = w t := by
        rw [hw', funext hw_eq]
        exact hβ u' u t fun s hs ↦ congrArg Prod.fst (ih s hs)
      have hu'_t : u' t = u t := by
        rw [hu', funext hu_eq]
        refine hα w' w t fun s hs ↦ ?_
        rcases lt_or_eq_of_le hs with hlt | rfl
        · exact congrArg Prod.snd (ih s hlt)
        · exact hw'_t
      exact Prod.ext hu'_t hw'_t
  exact Prod.ext (funext fun t ↦ congrArg Prod.fst (hpair t))
    (funext fun t ↦ congrArg Prod.snd (hpair t))

/-- The unique realized open-loop play `(u, w)` of a nonanticipative strategy `α` against a
strictly causal strategy `β`. -/
def discreteCausalPlay
    {α : (ℕ → W) → (ℕ → U)} (hα : DiscreteNonanticipative α)
    {β : (ℕ → U) → (ℕ → W)} (hβ : DiscreteStrictlyCausal β)
    [Nonempty U] : (ℕ → U) × (ℕ → W) :=
  Classical.choose (discrete_causal_play_existsUnique hα hβ).exists

/-- **13.08 Elliott–Kalton Lower-to-Upper Minimax Inequality in Discrete Causal Play.**
For any two-player zero-sum cost `J : (ℕ → U) → (ℕ → W) → ℝ` evaluated on unique causal
plays, the maximin value over strictly causal `β` (minimizer moves second using `α`) never
exceeds the minimax value over nonanticipative `α`, and the nonanticipative minimax value never
exceeds the open-loop minimax value `inf_u sup_w J u w`. -/
@[main_result, folklore]
theorem discreteGame_lower_le_upper
    [Nonempty U] [Nonempty W] (J : (ℕ → U) → (ℕ → W) → ℝ)
    (h_bdd_w : ∀ u : ℕ → U, BddAbove (range fun w : ℕ → W ↦ J u w))
    (h_bdd_β : ∀ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
      BddAbove (range fun β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β} ↦
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2))
    (h_bdd_α_low : ∀ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
      BddBelow (range fun α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α} ↦
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2))
    (h_bdd_α : BddBelow (range fun α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α} ↦
      ⨆ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2)) :
    (⨆ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
      ⨅ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) ≤
    (⨅ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
      ⨆ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) ∧
    (⨅ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
      ⨆ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) ≤
    (⨅ u : ℕ → U, ⨆ w : ℕ → W, J u w) := by
  have : Nonempty {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α} :=
    ⟨⟨fun _ _ ↦ Classical.arbitrary U, discreteNonanticipative_const _⟩⟩
  have : Nonempty {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β} :=
    ⟨⟨fun _ _ ↦ Classical.arbitrary W, discreteStrictlyCausal_const _⟩⟩
  refine ⟨?_, ?_⟩
  · refine ciSup_le fun β ↦ le_ciInf fun α ↦ ?_
    exact (ciInf_le (h_bdd_α_low β) α).trans (le_ciSup (h_bdd_β α) β)
  · refine le_ciInf fun u ↦ ?_
    let αu : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α} :=
      ⟨fun _ ↦ u, discreteNonanticipative_const u⟩
    refine (ciInf_le h_bdd_α αu).trans (ciSup_le fun β ↦ ?_)
    have hplay := Classical.choose_spec (discrete_causal_play_existsUnique αu.2 β.2).exists
    have hu_eq : (discreteCausalPlay αu.2 β.2).1 = u := hplay.1
    rw [hu_eq]
    exact le_ciSup (h_bdd_w u) (discreteCausalPlay αu.2 β.2).2

end DiscreteNonanticipative

end OptimizationDynamics.OptimalControl
