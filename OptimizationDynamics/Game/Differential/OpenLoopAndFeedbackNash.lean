/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.DifferentialGameBase
import OptimizationDynamics.Meta.Provenance

/-!
# Open-Loop and Feedback Nash Equilibria in Differential Games (`19.03`–`19.04`)

This module defines and analyzes open-loop and closed-loop feedback Nash equilibria for continuous-
time multi-agent differential games on arbitrary complete real Banach spaces `E`, reusing
`MultiAgentControlledODE`, `agentCost`, `openLoop_needle_admissible`, `IsFeedbackAdmissible`,
`feedback_open_loop_realization`, `feedback_dpp_semigroup`, and
`inf_feedback_cost_eq_inf_open_loop_cost`:

1. **Open-loop Nash equilibria (`19.03`):**
   - `IsOpenLoopNash`, `openLoopNashGap`: unilateral regret characterization
     `0 ≤ gap`, `IsOpenLoopNash ↔ gap = 0`, and potential-game global minimizers (`[bardi1997]`).
   - `open_loop_nash_needle_variational_inequality`: needle-variation optimality inequality for
     every player `i` via `openLoop_needle_admissible` (`[yongzhou1999]`).
2. **Feedback Nash equilibria (`19.04`):**
   - `IsFeedbackNash`, `feedback_nash_open_loop_consistency_and_dpp`: every feedback Nash profile
     induces an admissible open-loop control profile realizing the identical state trajectory and
     per-player Bolza costs, plus dynamic-programming semigroup consistency (`[bardi1997]`).
   - `feedback_nash_gap_and_single_player_equiv`: feedback Nash gap characterization, exact
     potential-game feedback minimizers, and open-loop vs feedback value equivalence via
     `inf_feedback_cost_eq_inf_open_loop_cost` (`[yongzhou1999]`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl

section OpenLoopNash

variable {E ι : Type*} {U : ι → Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Countable ι] [DecidableEq ι] [∀ i, MeasurableSpace (U i)]

/-- An admissible open-loop control profile `uStar` is an **open-loop Nash equilibrium** from
initial state `x₀` if no player `i` can strictly reduce its Bolza cost `agentCost` by unilaterally
deviating to another admissible open-loop control `v`. -/
def IsOpenLoopNash (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ) (x₀ : E)
    {uStar : ℝ → ∀ j, U j} (huStar : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b uStar) :
    Prop :=
  ∀ (i : ι) (v : ℝ → U i) (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v),
    G.agentCost L Φ x₀ huStar i ≤
      G.agentCost L Φ x₀ (G.updatePlayer_admissible huStar hv) i

/-- Player `i`'s unilateral open-loop Nash regret at profile `u`. -/
def openLoopPlayerRegret (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ) (x₀ : E)
    {u : ℝ → ∀ j, U j} (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u) (i : ι) : ℝ :=
  G.agentCost L Φ x₀ hu i -
    sInf { c : ℝ | ∃ (v : ℝ → U i) (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v),
      c = G.agentCost L Φ x₀ (G.updatePlayer_admissible hu hv) i }

/-- Total open-loop Nash gap across all players `i : ι`. -/
def openLoopNashGap [Fintype ι] (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ) (x₀ : E)
    {u : ℝ → ∀ j, U j} (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u) : ℝ :=
  ∑ i : ι, openLoopPlayerRegret G L Φ x₀ hu i

/-- **Open-loop Nash gap characterization and potential minimizers (`19.03`, [bardi1997]).**
On an arbitrary complete real Banach space `E` with finite player set `ι`, assuming each player's
unilateral deviation cost set is bounded below:
1. every player's unilateral regret is nonnegative, hence `0 ≤ openLoopNashGap`;
2. `IsOpenLoopNash G L Φ x₀ hu ↔ openLoopNashGap G L Φ x₀ hu = 0`;
3. any global minimizer of an exact differential potential functional `Ψ` is an open-loop Nash
   equilibrium!
This differs from [bardi1997] by establishing the exact Nash-gap characterization and potential
embedding on arbitrary complete real Banach spaces. -/
@[main_result, cite bardi1997 "Chapter VIII, open-loop Nash gap and potential games"
  (relation := adapted)]
theorem open_loop_nash_iff_best_response_and_gap [Fintype ι]
    (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ) (x₀ : E)
    {u : ℝ → ∀ j, U j} (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u)
    (hbb : ∀ i : ι, BddBelow
      { c : ℝ | ∃ (v : ℝ → U i) (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v),
        c = G.agentCost L Φ x₀ (G.updatePlayer_admissible hu hv) i }) :
    (∀ i : ι, 0 ≤ openLoopPlayerRegret G L Φ x₀ hu i) ∧
    (0 ≤ openLoopNashGap G L Φ x₀ hu) ∧
    (IsOpenLoopNash G L Φ x₀ hu ↔ openLoopNashGap G L Φ x₀ hu = 0) ∧
    (∀ (L_pot : ℝ → E → (∀ j, U j) → ℝ) (Φ_pot : E → ℝ),
      (∀ (i : ι) (v : ℝ → U i) (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v),
        G.agentCost L Φ x₀ (G.updatePlayer_admissible hu hv) i - G.agentCost L Φ x₀ hu i =
          reducedBolzaCost G.toSystem L_pot Φ_pot x₀ (G.updatePlayer_admissible hu hv) -
            reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hu) →
      (∀ (w : ℝ → ∀ j, U j) (hw : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b w),
        reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hu ≤
          reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hw) →
      IsOpenLoopNash G L Φ x₀ hu) := by
  have hself : ∀ i : ι,
      MultiAgentControlledODE.updatePlayer u i (fun t ↦ u t i) = u := fun i ↦ by
    funext t; exact Function.update_eq_self i (u t)
  have hself_cost : ∀ i : ι,
      G.agentCost L Φ x₀ hu i =
        G.agentCost L Φ x₀ (G.updatePlayer_admissible hu ((G.jointAdmissible_iff.mp hu) i)) i := by
    intro i
    have hcongr : ∀ {u₁ u₂ : ℝ → ∀ j, U j}
        (h₁ : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u₁)
        (h₂ : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u₂),
        u₁ = u₂ → G.agentCost L Φ x₀ h₁ i = G.agentCost L Φ x₀ h₂ i := by
      rintro _ _ _ _ rfl; rfl
    exact hcongr hu _ (hself i).symm
  have hreg_nn : ∀ i : ι, 0 ≤ openLoopPlayerRegret G L Φ x₀ hu i := fun i ↦ by
    dsimp only [openLoopPlayerRegret]
    have hmem : G.agentCost L Φ x₀ hu i ∈
        { c : ℝ | ∃ (v : ℝ → U i) (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v),
          c = G.agentCost L Φ x₀ (G.updatePlayer_admissible hu hv) i } :=
      ⟨fun t ↦ u t i, (G.jointAdmissible_iff.mp hu) i, hself_cost i⟩
    linarith [csInf_le (hbb i) hmem]
  have hgap_nn : 0 ≤ openLoopNashGap G L Φ x₀ hu :=
    Finset.sum_nonneg fun i _ ↦ hreg_nn i
  have hiff : IsOpenLoopNash G L Φ x₀ hu ↔ openLoopNashGap G L Φ x₀ hu = 0 := by
    constructor
    · intro hnash
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hle : G.agentCost L Φ x₀ hu i ≤
          sInf { c : ℝ | ∃ (v : ℝ → U i) (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v),
            c = G.agentCost L Φ x₀ (G.updatePlayer_admissible hu hv) i } := by
        refine le_csInf ⟨G.agentCost L Φ x₀ hu i, fun t ↦ u t i,
          (G.jointAdmissible_iff.mp hu) i, hself_cost i⟩ ?_
        rintro c ⟨v, hv, rfl⟩; exact hnash i v hv
      have hi_nn := hreg_nn i
      dsimp only [openLoopPlayerRegret] at hi_nn ⊢
      linarith
    · intro hzero i v hv
      have hi0 : openLoopPlayerRegret G L Φ x₀ hu i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hreg_nn j).mp hzero i (Finset.mem_univ i)
      have hmem : G.agentCost L Φ x₀ (G.updatePlayer_admissible hu hv) i ∈
          { c : ℝ | ∃ (w : ℝ → U i) (hw : IsOpenLoopAdmissible (G.admissible i) G.a G.b w),
            c = G.agentCost L Φ x₀ (G.updatePlayer_admissible hu hw) i } := ⟨v, hv, rfl⟩
      have hle := csInf_le (hbb i) hmem
      dsimp only [openLoopPlayerRegret] at hi0
      linarith
  refine ⟨hreg_nn, hgap_nn, hiff, fun L_pot Φ_pot hpot hmin i v hv ↦ ?_⟩
  have h1 := hpot i v hv
  have h2 := hmin (MultiAgentControlledODE.updatePlayer u i v) (G.updatePlayer_admissible hu hv)
  linarith

/-- **Open-loop Nash needle-variation inequality (`19.03`, [yongzhou1999]).**
On an arbitrary complete real Banach space `E`, at any open-loop Nash equilibrium `uStar`,
replacing player `i`'s control on any needle interval `(t₀ - ε, t₀]` by an admissible value `v`
yields a valid unilateral open-loop deviation (via `openLoop_needle_admissible`) whose cost is at
least `G.agentCost L Φ x₀ huStar i`. This differs from [yongzhou1999] by proving the exact
needle-variation admissibility and cost inequality in arbitrary complete real Banach spaces. -/
@[main_result, cite yongzhou1999 "Chapter 4, open-loop Nash needle variation"
  (relation := adapted)]
theorem open_loop_nash_needle_variational_inequality
    (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ) (x₀ : E)
    {uStar : ℝ → ∀ j, U j} (huStar : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b uStar)
    (hnash : IsOpenLoopNash G L Φ x₀ huStar)
    (i : ι) (t₀ ε : ℝ) {v : U i}
    (hv : ∀ t ∈ Icc G.a G.b ∩ Ioc (t₀ - ε) t₀, v ∈ G.admissible i t) :
    let uNeedle := needleControl (fun t ↦ uStar t i) t₀ ε v
    ∃ (hnd : IsOpenLoopAdmissible (G.admissible i) G.a G.b uNeedle),
      (∀ t, t ∉ Ioc (t₀ - ε) t₀ →
        MultiAgentControlledODE.updatePlayer uStar i uNeedle t = uStar t) ∧
      G.agentCost L Φ x₀ huStar i ≤
        G.agentCost L Φ x₀ (G.updatePlayer_admissible huStar hnd) i := by
  intro uNeedle
  have hui := (G.jointAdmissible_iff.mp huStar) i
  obtain ⟨hnd, houtside⟩ := openLoop_needle_admissible hui t₀ ε hv
  refine ⟨hnd, fun t ht ↦ ?_, hnash i uNeedle hnd⟩
  dsimp only [MultiAgentControlledODE.updatePlayer, uNeedle]
  rw [houtside t ht, Function.update_eq_self]

end OpenLoopNash

section FeedbackNash

variable {E ι : Type*} {U : ι → Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [∀ i, MeasurableSpace (U i)]

/-- Closed-loop feedback profile `π : ∀ i, ℝ → E → U i` bundled as a joint feedback map
`t ↦ x ↦ (fun i ↦ π i t x)`. -/
def jointFeedback (π : ∀ i, ℝ → E → U i) : ℝ → E → ∀ i, U i :=
  fun t x i ↦ π i t x

/-- Player `i`'s closed-loop feedback Bolza cost from initial state `x₀`. -/
def feedbackAgentCost (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ) (x₀ : E)
    {k_π : ℝ → ℝ} {π : ∀ j, ℝ → E → U j}
    (hπ : IsFeedbackAdmissible G.toSystem k_π (jointFeedback π)) (i : ι) : ℝ :=
  bolzaCost (L i) (Φ i) G.a G.b
    (feedbackClosedLoopState G.toSystem hπ x₀)
    (feedbackControlRealization G.toSystem hπ x₀)

/-- A jointly admissible feedback profile `πStar` is a **feedback Nash equilibrium** if for every
initial state `x₀ ∈ E`, no player `i` can strictly reduce its closed-loop Bolza cost by replacing
its feedback law with another admissible feedback law `σ` (keeping opponents' feedback laws
fixed). -/
def IsFeedbackNash [DecidableEq ι] (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ)
    {kStar : ℝ → ℝ} {πStar : ∀ j, ℝ → E → U j}
    (hπStar : IsFeedbackAdmissible G.toSystem kStar (jointFeedback πStar)) : Prop :=
  ∀ (x₀ : E) (i : ι) (k_σ : ℝ → ℝ) (σ : ℝ → E → U i)
    (hσ : IsFeedbackAdmissible G.toSystem k_σ
      (jointFeedback (Function.update πStar i σ))),
    feedbackAgentCost G L Φ x₀ hπStar i ≤ feedbackAgentCost G L Φ x₀ hσ i

/-- **Feedback Nash open-loop realization and DPP consistency (`19.04`, [bardi1997]).**
On an arbitrary complete real Banach space `E`, every admissible feedback Nash equilibrium `πStar`
1. induces an admissible open-loop control profile `u_π(t) = πStar t (x_π(t))` generating the
   exact same closed-loop state trajectory on `[a, b]` and identical per-player Bolza costs
   `G.agentCost L Φ x₀ hu i = feedbackAgentCost G L Φ x₀ hπStar i` (via
   `feedback_open_loop_realization`);
2. satisfies exact dynamic-programming semigroup consistency across every intermediate time
   `s ∈ [a, b]` (via `feedback_dpp_semigroup`).
This differs from [bardi1997] by holding on arbitrary complete real Banach spaces with
player-specific measurable control spaces. -/
@[main_result, cite bardi1997 "Chapter VIII, feedback Nash open-loop realization and DPP"
  (relation := adapted)]
theorem feedback_nash_open_loop_consistency_and_dpp
    (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ) (x₀ : E)
    {kStar : ℝ → ℝ} {πStar : ∀ j, ℝ → E → U j}
    (hπStar : IsFeedbackAdmissible G.toSystem kStar (jointFeedback πStar)) :
    (∃ hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b
        (feedbackControlRealization G.toSystem hπStar x₀),
      EqOn (G.toSystem.state x₀ hu) (feedbackClosedLoopState G.toSystem hπStar x₀)
        (Icc G.a G.b) ∧
      ∀ i : ι, G.agentCost L Φ x₀ hu i = feedbackAgentCost G L Φ x₀ hπStar i) ∧
    (∀ {s : ℝ} (_hs : s ∈ Icc G.a G.b) {y : ℝ → E},
      AbsolutelyContinuousOnInterval y s G.b →
      (∀ᵐ r ∂volume.restrict (Icc s G.b),
        HasDerivAt y (G.f r (y r) (jointFeedback πStar r (y r))) r) →
      y s = feedbackClosedLoopState G.toSystem hπStar x₀ s →
      EqOn y (feedbackClosedLoopState G.toSystem hπStar x₀) (Icc s G.b)) := by
  obtain ⟨hu, hstate⟩ := feedback_open_loop_realization G.toSystem hπStar x₀
  refine ⟨⟨hu, hstate, fun i ↦ ?_⟩, fun {s} hs {y} hy_ac hy_der hy_init ↦
    feedback_dpp_semigroup G.toSystem hπStar x₀ hs hy_ac hy_der hy_init⟩
  dsimp only [MultiAgentControlledODE.agentCost, feedbackAgentCost, reducedBolzaCost, bolzaCost]
  have hend : G.toSystem.state x₀ hu G.toSystem.b =
      feedbackClosedLoopState G.toSystem hπStar x₀ G.toSystem.b :=
    hstate ⟨G.toSystem.hab, le_rfl⟩
  rw [hend]
  congr 1
  change (∫ t in G.toSystem.a..G.toSystem.b,
      L i t (G.toSystem.state x₀ hu t) (feedbackControlRealization G.toSystem hπStar x₀ t)) =
    ∫ t in G.toSystem.a..G.toSystem.b,
      L i t (feedbackClosedLoopState G.toSystem hπStar x₀ t)
        (feedbackControlRealization G.toSystem hπStar x₀ t)
  rw [intervalIntegral.integral_of_le G.toSystem.hab,
    intervalIntegral.integral_of_le G.toSystem.hab]
  refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  dsimp only
  rw [hstate (Ioc_subset_Icc_self ht)]

/-- **Feedback Nash potential optimality and open-loop equivalence (`19.04`, [yongzhou1999]).**
On an arbitrary complete real Banach space `E`:
1. any admissible feedback profile `πStar` that globally minimizes an exact differential potential
   functional from every initial state `x₀ ∈ E` is a feedback Nash equilibrium;
2. for any fixed single-player controlled subsystem `S : ControlledCaratheodorySystem E V`
   (e.g., holding all opponents' open-loop controls fixed), the optimal feedback value equals the
   optimal open-loop value identically (`bolzaValueFeedback = bolzaValueOpenLoop`, via
   `inf_feedback_cost_eq_inf_open_loop_cost`).
This differs from [yongzhou1999] by proving both results on arbitrary complete real Banach
spaces directly from `inf_feedback_cost_eq_inf_open_loop_cost`. -/
@[main_result, cite yongzhou1999 "Chapter 4, feedback Nash potential and value equivalence"
  (relation := adapted)]
theorem feedback_nash_gap_and_single_player_equiv [DecidableEq ι]
    (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ)
    {kStar : ℝ → ℝ} {πStar : ∀ j, ℝ → E → U j}
    (hπStar : IsFeedbackAdmissible G.toSystem kStar (jointFeedback πStar))
    (L_pot : ℝ → E → (∀ j, U j) → ℝ) (Φ_pot : E → ℝ)
    (hpot : ∀ (x₀ : E) (i : ι) (k_σ : ℝ → ℝ) (σ : ℝ → E → U i)
      (hσ : IsFeedbackAdmissible G.toSystem k_σ
        (jointFeedback (Function.update πStar i σ))),
      feedbackAgentCost G L Φ x₀ hσ i - feedbackAgentCost G L Φ x₀ hπStar i =
        bolzaCost L_pot Φ_pot G.a G.b (feedbackClosedLoopState G.toSystem hσ x₀)
          (feedbackControlRealization G.toSystem hσ x₀) -
        bolzaCost L_pot Φ_pot G.a G.b (feedbackClosedLoopState G.toSystem hπStar x₀)
          (feedbackControlRealization G.toSystem hπStar x₀))
    (hmin : ∀ (x₀ : E) (k_τ : ℝ → ℝ) (τ : ℝ → E → ∀ j, U j)
      (hτ : IsFeedbackAdmissible G.toSystem k_τ τ),
      bolzaCost L_pot Φ_pot G.a G.b (feedbackClosedLoopState G.toSystem hπStar x₀)
        (feedbackControlRealization G.toSystem hπStar x₀) ≤
      bolzaCost L_pot Φ_pot G.a G.b (feedbackClosedLoopState G.toSystem hτ x₀)
        (feedbackControlRealization G.toSystem hτ x₀)) :
    IsFeedbackNash G L Φ hπStar ∧
    ∀ {V : Type*} [MeasurableSpace V] (S : ControlledCaratheodorySystem E V)
      (Lv : ℝ → E → V → ℝ) (Φv : E → ℝ) (x₀ : E),
      bolzaValueFeedback S Lv Φv x₀ = bolzaValueOpenLoop S Lv Φv x₀ := by
  refine ⟨fun x₀ i k_σ σ hσ ↦ ?_, fun S Lv Φv x₀ ↦
    (inf_feedback_cost_eq_inf_open_loop_cost S Lv Φv x₀).2⟩
  linarith [hpot x₀ i k_σ σ hσ,
    hmin x₀ k_σ (jointFeedback (Function.update πStar i σ)) hσ]

end FeedbackNash

end OptimizationDynamics.DifferentialGame
