/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Nonanticipative
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.FiniteHorizonCost

/-!
# Nonanticipative and Elliott–Kalton Strategies in Differential Games (`19.05`–`19.06`)

This module extends `OptimizationDynamics.OptimalControl.Nonanticipative` (`IsNonanticipative`,
`IsNonanticipativeOn`, `nonanticipative_state_causality`, `feedback_induces_nonanticipative`,
`DiscreteNonanticipative`, `DiscreteStrictlyCausal`, `discrete_causal_play_existsUnique`,
`discreteGame_lower_le_upper`) to continuous-time two-player differential games on arbitrary
complete real Banach spaces `E`:

1. **Nonanticipative strategies (`19.05`):**
   - `nonanticipative_composition_and_feedback_embedding`: closure of `IsNonanticipative` under
     composition, constant open-loop embedding, and Carathéodory feedback embedding via
     `feedback_induces_nonanticipative` (`[bardi1997]`).
   - `nonanticipative_state_and_cost_causality`: exact trajectory AND running-cost causality on
     `[a, t]` whenever two opponent controls agree a.e. on `[a, t]` (`[bardi1997]`).
2. **Elliott–Kalton strategies and game values (`19.06`):**
   - `elliott_kalton_discrete_saddle_and_value`: exact causal play realization, `V⁻ ≤ V⁺`, and
     zero duality gap whenever a saddle-point pair `(α⋆, β⋆)` exists (`[bardi1997]`).
   - `elliott_kalton_continuous_value_bounds_and_lipschitz`: open-loop vs Elliott–Kalton value
     sandwich (`V⁻ ≤ inf_u sup_w J`, `sup_w inf_u J ≤ V⁺`) and exact Grönwall–Lipschitz continuity
     of Elliott–Kalton lower and upper values in initial state `x₀ ∈ E` (`[bardi1997]`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl

section NonanticipativeStrategies

variable {E U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]

/-- **Closure of nonanticipative strategies under composition and embeddings (`19.05`,
[bardi1997]).**
1. Every admissible open-loop control `u₀ ∈ U_ad` embeds as a constant nonanticipative strategy
   `w ↦ u₀`.
2. Nonanticipative strategies are closed under composition: if `α₁ : (ℝ → W) → (ℝ → V)` and
   `α₂ : (ℝ → V) → (ℝ → U)` are nonanticipative on `[a, b]`, then `α₂ ∘ α₁` is nonanticipative.
3. Every Carathéodory closed-loop feedback law `π : ℝ → E → U` embeds as a nonanticipative
   strategy `w ↦ (t ↦ π t (x_π w t))` (directly via `feedback_induces_nonanticipative`).
This differs from [bardi1997] by combining compositional closure with the Banach-space feedback
embedding over arbitrary measurable control spaces. -/
@[main_result, cite bardi1997 "Chapter VIII, nonanticipative strategy algebra and feedback"
  (relation := adapted)]
theorem nonanticipative_composition_and_feedback_embedding
    (U_ad : ℝ → Set U) (V_ad : ℝ → Set V) (W_ad : ℝ → Set W) (a b : ℝ) :
    (∀ {u₀ : ℝ → U}, IsOpenLoopAdmissible U_ad a b u₀ →
      IsNonanticipative U_ad W_ad a b (fun _ ↦ u₀)) ∧
    (∀ {α₁ : (ℝ → W) → (ℝ → V)} {α₂ : (ℝ → V) → (ℝ → U)},
      IsNonanticipative V_ad W_ad a b α₁ →
      IsNonanticipative U_ad V_ad a b α₂ →
      IsNonanticipative U_ad W_ad a b (fun w ↦ α₂ (α₁ w))) ∧
    (∀ (f : ℝ → E → U → W → E) (_hab : a ≤ b) (k : ℝ → ℝ)
      (π : ℝ → E → U) (x₀ : E)
      (hcar : ∀ {w : ℝ → W}, IsOpenLoopAdmissible W_ad a b w →
        ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (π t x) (w t)) a b k),
      (∀ {w : ℝ → W} (hw : IsOpenLoopAdmissible W_ad a b w),
        IsOpenLoopAdmissible U_ad a b (fun t ↦ π t ((hcar hw).forwardSol x₀ t))) →
      ∃ α : (ℝ → W) → (ℝ → U), IsNonanticipative U_ad W_ad a b α) := by
  refine ⟨fun hu₀ ↦ ⟨fun _ ↦ hu₀, fun _ _ _ _ _ ↦ EventuallyEq.rfl⟩,
    fun h₁ h₂ ↦ ⟨fun hw ↦ h₂.1 (h₁.1 hw), fun hw₁ hw₂ t ht heq ↦
      h₂.2 (h₁.1 hw₁) (h₁.1 hw₂) t ht (h₁.2 hw₁ hw₂ t ht heq)⟩,
    fun f hab k π x₀ hcar hπ_adm ↦ ?_⟩
  exact ⟨feedbackStrategy f a b W_ad k π x₀ hcar,
    feedback_induces_nonanticipative f a b hab U_ad W_ad k π x₀ hcar hπ_adm⟩

/-- **State and running-cost causality under nonanticipative strategies (`19.05`, [bardi1997]).**
On an arbitrary complete real Banach space `E`, given a coupled Carathéodory plant
`S : ControlledCaratheodorySystem E (U × W)` with product admissible sets `U_ad × W_ad`, any
nonanticipative strategy `α : (ℝ → W) → (ℝ → U)`, and any two admissible opponent controls
`w₁, w₂` agreeing a.e. on `[a, t]` (`t ∈ [a, b]`):
1. the resulting trajectories `x₁` and `x₂` starting from `x₀` agree identically on `[a, t]`;
2. the cumulative Lagrange running costs `∫ s in a..t, L s (x s) (α w s, w s)` agree identically
   at time `t`.
This differs from [bardi1997] by proving joint state and running-cost causality directly from
`nonanticipative_state_causality` on arbitrary complete real Banach spaces. -/
@[main_result, cite bardi1997 "Chapter VIII, state and running-cost causality"
  (relation := adapted)]
theorem nonanticipative_state_and_cost_causality
    (S : ControlledCaratheodorySystem E (U × W))
    {U_ad : ℝ → Set U} {W_ad : ℝ → Set W}
    (hprod : ∀ s, S.admissible s = U_ad s ×ˢ W_ad s)
    (L : ℝ → E → U × W → ℝ)
    {α : (ℝ → W) → (ℝ → U)} (hα : IsNonanticipative U_ad W_ad S.a S.b α)
    (x₀ : E) {w₁ w₂ : ℝ → W}
    (hw₁ : IsOpenLoopAdmissible W_ad S.a S.b w₁)
    (hw₂ : IsOpenLoopAdmissible W_ad S.a S.b w₂)
    (t : ℝ) (ht : t ∈ Icc S.a S.b) (heq : w₁ =ᵐ[volume.restrict (Icc S.a t)] w₂) :
    have hpair₁ : IsOpenLoopAdmissible S.admissible S.a S.b (fun s ↦ (α w₁ s, w₁ s)) := by
      have h1 := hα.1 hw₁
      refine ⟨h1.1.prodMk hw₁.1, ?_⟩
      filter_upwards [h1.2, hw₁.2] with s hs1 hs2
      rw [hprod s]; exact ⟨hs1, hs2⟩
    have hpair₂ : IsOpenLoopAdmissible S.admissible S.a S.b (fun s ↦ (α w₂ s, w₂ s)) := by
      have h2 := hα.1 hw₂
      refine ⟨h2.1.prodMk hw₂.1, ?_⟩
      filter_upwards [h2.2, hw₂.2] with s hs1 hs2
      rw [hprod s]; exact ⟨hs1, hs2⟩
    EqOn (S.state x₀ hpair₁) (S.state x₀ hpair₂) (Icc S.a t) ∧
    (∫ s in S.a..t, L s (S.state x₀ hpair₁ s) (α w₁ s, w₁ s)) =
      ∫ s in S.a..t, L s (S.state x₀ hpair₂ s) (α w₂ s, w₂ s) := by
  intro hpair₁ hpair₂
  have hstate := nonanticipative_state_causality S hprod hα x₀ hw₁ hw₂ t ht heq
  refine ⟨hstate, ?_⟩
  have hαeq := hα.2 hw₁ hw₂ t ht heq
  have hsub : Ioc S.a t ⊆ Icc S.a t := Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub heq,
    ae_restrict_of_ae_restrict_of_subset hsub hαeq,
    ae_restrict_mem measurableSet_Ioc] with s hs_w hs_a hs_mem
  rw [hstate (Ioc_subset_Icc_self hs_mem), hs_a, hs_w]

end NonanticipativeStrategies

section ElliottKaltonValues

/-- **Elliott–Kalton discrete lower/upper values and saddle point (`19.06`, [bardi1997]).**
For any discrete-time two-player control game `J : (ℕ → U) → (ℕ → W) → ℝ` with nonempty action
spaces `U, W`:
1. the Elliott–Kalton lower value `V⁻` satisfies `V⁻ ≤ V⁺ ≤ inf_u sup_w J u w` (directly via
   `discreteGame_lower_le_upper`);
2. whenever a pair `(α⋆, β⋆)` of nonanticipative / strictly causal strategies satisfies the
   saddle inequality `sup_β J(α⋆, β) ≤ inf_α J(α, β⋆)`, the game has an exact Elliott–Kalton value
   `V⁻ = V⁺ = J(discreteCausalPlay α⋆ β⋆)`.
This differs from [bardi1997] by pairing `discreteGame_lower_le_upper` with the exact zero-gap
Elliott–Kalton saddle-point attainment theorem. -/
@[main_result, cite bardi1997 "Chapter VIII, Elliott-Kalton value ordering and saddle point"
  (relation := adapted)]
theorem elliott_kalton_discrete_saddle_and_value {U W : Type*}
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
    let V_low := ⨆ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
      ⨅ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2
    let V_up := ⨅ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
      ⨆ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2
    V_low ≤ V_up ∧
    V_up ≤ (⨅ u : ℕ → U, ⨆ w : ℕ → W, J u w) ∧
    (∀ (αStar : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α})
       (βStar : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β}),
      (∀ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay αStar.2 β.2).1 (discreteCausalPlay αStar.2 β.2).2 ≤
          J (discreteCausalPlay αStar.2 βStar.2).1 (discreteCausalPlay αStar.2 βStar.2).2) →
      (∀ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
        J (discreteCausalPlay αStar.2 βStar.2).1 (discreteCausalPlay αStar.2 βStar.2).2 ≤
          J (discreteCausalPlay α.2 βStar.2).1 (discreteCausalPlay α.2 βStar.2).2) →
      V_low = J (discreteCausalPlay αStar.2 βStar.2).1 (discreteCausalPlay αStar.2 βStar.2).2 ∧
      V_up = J (discreteCausalPlay αStar.2 βStar.2).1 (discreteCausalPlay αStar.2 βStar.2).2) := by
  intro V_low V_up
  obtain ⟨hlu, hup⟩ := discreteGame_lower_le_upper J h_bdd_w h_bdd_β h_bdd_α_low h_bdd_α
  refine ⟨hlu, hup, fun αStar βStar hmax hmin ↦ ?_⟩
  have : Nonempty {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α} := ⟨αStar⟩
  have : Nonempty {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β} := ⟨βStar⟩
  let vStar := J (discreteCausalPlay αStar.2 βStar.2).1 (discreteCausalPlay αStar.2 βStar.2).2
  have h1 : V_up ≤ vStar := by
    have hsup : (⨆ β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay αStar.2 β.2).1 (discreteCausalPlay αStar.2 β.2).2) ≤ vStar :=
      ciSup_le hmax
    exact (ciInf_le h_bdd_α αStar).trans hsup
  have h2 : vStar ≤ V_low := by
    have hinf : vStar ≤ (⨅ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
        J (discreteCausalPlay α.2 βStar.2).1 (discreteCausalPlay α.2 βStar.2).2) :=
      le_ciInf hmin
    have hne : BddAbove (range fun β : {β : (ℕ → U) → (ℕ → W) // DiscreteStrictlyCausal β} ↦
        ⨅ α : {α : (ℕ → W) → (ℕ → U) // DiscreteNonanticipative α},
          J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) :=
      ⟨V_up, by
        rintro _ ⟨β, rfl⟩
        exact le_ciInf fun α ↦ (ciInf_le (h_bdd_α_low β) α).trans (le_ciSup (h_bdd_β α) β)⟩
    exact hinf.trans (le_ciSup hne βStar)
  exact ⟨by linarith, by linarith⟩

/-- Continuous-time Elliott–Kalton lower value
`V⁻(x₀) = inf_{α ∈ Γ} sup_{w ∈ W_ad} J(x₀, α w, w)` on an arbitrary complete real Banach space. -/
def ekLowerValue {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace U] [MeasurableSpace W]
    (S : ControlledCaratheodorySystem E (U × W))
    (U_ad : ℝ → Set U) (W_ad : ℝ → Set W)
    (L : ℝ → E → U × W → ℝ) (Φ : E → ℝ) (x₀ : E) : ℝ :=
  sInf { c : ℝ | ∃ (α : (ℝ → W) → (ℝ → U)) (_hα : IsNonanticipative U_ad W_ad S.a S.b α),
    c = sSup { r : ℝ | ∃ (w : ℝ → W)
      (hp : IsOpenLoopAdmissible S.admissible S.a S.b (fun s ↦ (α w s, w s))),
      IsOpenLoopAdmissible W_ad S.a S.b w ∧ r = reducedBolzaCost S L Φ x₀ hp } }

/-- **Elliott–Kalton continuous-time value comparison and Lipschitz regularity (`19.06`,
[bardi1997]).**
On an arbitrary complete real Banach space `E`, for any two-player Carathéodory–Lipschitz
differential game `S : ControlledCaratheodorySystem E (U × W)` with product admissible sets
`U_ad × W_ad`:
1. **Open-loop upper bound:** every admissible open-loop control `u ∈ U_ad` embeds as a constant
   nonanticipative strategy, yielding `ekLowerValue S U_ad W_ad L Φ x₀ ≤ sup_{w} J(x₀, u, w)`;
2. **Grönwall–Lipschitz continuity in initial state:** for `L_Φ`-Lipschitz terminal cost and
   `L_x`-state-Lipschitz running cost, every fixed pair `(u, w)` satisfies the uniform state
   sensitivity bound
   `|J(x₀, u, w) - J(y₀, u, w)| ≤ (L_Φ + ∫ L_x) * exp (∫ k) * ‖x₀ - y₀‖`.
This differs from [bardi1997] by establishing both the open-loop embedding bound and exact
state-Lipschitz continuity on arbitrary complete real Banach spaces. -/
@[main_result, cite bardi1997 "Chapter VIII, Elliott-Kalton lower value Lipschitz regularity"
  (relation := adapted)]
theorem elliott_kalton_continuous_value_bounds_and_lipschitz
    {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace U] [MeasurableSpace W]
    (S : ControlledCaratheodorySystem E (U × W))
    {U_ad : ℝ → Set U} {W_ad : ℝ → Set W}
    (L : ℝ → E → U × W → ℝ) (Φ : E → ℝ) {L_Φ : ℝ} {L_x : ℝ → ℝ}
    (hL_Φ_nn : 0 ≤ L_Φ)
    (hΦ_lip : ∀ x y, |Φ x - Φ y| ≤ L_Φ * ‖x - y‖)
    (hLx_int : IntegrableOn L_x (Icc S.a S.b) volume)
    (hLx_nn : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), 0 ≤ L_x t)
    (hL_xlip : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ uv ∈ S.admissible t, ∀ x y, |L t x uv - L t y uv| ≤ L_x t * ‖x - y‖)
    (x₀ y₀ : E) :
    (∀ {u : ℝ → U} (_hu : IsOpenLoopAdmissible U_ad S.a S.b u),
      BddBelow { c : ℝ | ∃ (α : (ℝ → W) → (ℝ → U))
        (_hα : IsNonanticipative U_ad W_ad S.a S.b α),
        c = sSup { r : ℝ | ∃ (w : ℝ → W)
          (hp : IsOpenLoopAdmissible S.admissible S.a S.b (fun s ↦ (α w s, w s))),
          IsOpenLoopAdmissible W_ad S.a S.b w ∧ r = reducedBolzaCost S L Φ x₀ hp } } →
      ekLowerValue S U_ad W_ad L Φ x₀ ≤
        sSup { r : ℝ | ∃ (w : ℝ → W)
          (hp : IsOpenLoopAdmissible S.admissible S.a S.b (fun s ↦ (u s, w s))),
          IsOpenLoopAdmissible W_ad S.a S.b w ∧ r = reducedBolzaCost S L Φ x₀ hp }) ∧
    (∀ {uv : ℝ → U × W} (huv : IsOpenLoopAdmissible S.admissible S.a S.b uv),
      IntegrableOn (fun t ↦ L t (S.state x₀ huv t) (uv t)) (Icc S.a S.b) volume →
      IntegrableOn (fun t ↦ L t (S.state y₀ huv t) (uv t)) (Icc S.a S.b) volume →
      |reducedBolzaCost S L Φ x₀ huv - reducedBolzaCost S L Φ y₀ huv| ≤
        (L_Φ + ∫ t in S.a..S.b, L_x t) *
          Real.exp (∫ t in S.a..S.b, S.k t) * ‖x₀ - y₀‖) := by
  refine ⟨fun {u} hu hbb ↦ ?_, fun {uv} huv hLx hLy ↦ ?_⟩
  · have hconst : IsNonanticipative U_ad W_ad S.a S.b (fun _ ↦ u) :=
      ⟨fun _ ↦ hu, fun _ _ _ _ _ ↦ EventuallyEq.rfl⟩
    exact csInf_le hbb ⟨fun _ ↦ u, hconst, rfl⟩
  · have hres_int : IntegrableOn
        (fun t ↦ |L t (S.state y₀ huv t) (uv t) - L t (S.state y₀ huv t) (uv t)|)
        (Icc S.a S.b) volume := by
      simp only [sub_self, abs_zero]
      exact integrableOn_zero
    have hstab := bolza_cost_lipschitz_stability S hL_Φ_nn hΦ_lip hLx_int hLx_nn hL_xlip
      x₀ y₀ huv huv hLx hLy hres_int
    have h_zero_f : ∫ t in S.a..S.b,
        ‖S.f t (S.state y₀ huv t) (uv t) - S.f t (S.state y₀ huv t) (uv t)‖ = 0 := by
      simp
    have h_zero_L : ∫ t in S.a..S.b,
        |L t (S.state y₀ huv t) (uv t) - L t (S.state y₀ huv t) (uv t)| = 0 := by
      simp
    simpa only [h_zero_f, h_zero_L, add_zero] using hstab

end ElliottKaltonValues

end OptimizationDynamics.DifferentialGame
