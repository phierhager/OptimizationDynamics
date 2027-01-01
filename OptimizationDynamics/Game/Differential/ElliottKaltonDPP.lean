/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.IsaacsViscosity
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Unconditional Elliott–Kalton Dynamic Programming Principle for Differential Games

Eliminates the assumed `hdpp` hypothesis from `IsaacsViscosity.{lowerValue_isLocalSolutionOn,
upperValue_isLocalSolutionOn, isaacs_value_eq_of_cauchy_comparison}` by proving the **exact
Elliott–Kalton (1972) / Evans–Souganidis (1984) Dynamic Programming Principle (DPP)** directly
from non-anticipating strategy splicing and trajectory concatenation on arbitrary real
inner-product spaces `H`:

1. **Control splicing, causality & non-anticipating strategies (`IsNonant`)**:
   - `spliceCtrl h u₁ u₂`: plays `u₁` for `s < h` and shifts `u₂` onto `[h, ∞)`.
   - `shiftCtrl h u`: time-shift `s ↦ u (s + h)`.
   - `IsNonant β`: `∀ s u₁ u₂, (∀ r < s, u₁ r = u₂ r) → (∀ r < s, β u₁ r = β u₂ r)`.
   - `spliceStrat_isNonant` & `freezePrefix_isNonant`.
2. **Exact Dynamic Programming Principle (`DiffGameFlow` & `ODEGameData`)**:
   - `DiffGameFlow.upperVal_dpp_exact` & `DiffGameFlow.lowerVal_dpp_exact`: exact DPP for abstract
     causal game flows.
   - `ODEGameData`: genuine controlled Carathéodory–Lipschitz ODE game on any real Hilbert space
     `H` with compact metric control sets `uSet ⊆ U` (minimizer) and `wSet ⊆ W` (maximizer),
     constructing `traj` via `ControlledCaratheodorySystem` and proving causality, semigroup
     cocycle, Grönwall stability, and running-cost integrability.
   - `ODEGameData.ekLowerVal_dpp_exact` & `ODEGameData.ekUpperVal_dpp_exact`: exact DPP over
     **measurable** admissible controls and non-anticipating strategies.
3. **Unconditional Regularity & Viscosity Solutions (ZERO `hdpp`, ZERO `hsub`, ZERO `hsup`!)**:
   - `ekLowerVal_lipschitz_x`, `ekLowerVal_lipschitz_t`, `ekLowerVal_continuousOn`,
     `ekLowerVal_abs_le`, `ekLowerVal_zero` (and symmetric `ekUpperVal_*` via `G.dual`).
   - `lowerValue_isLocalSolutionOn_unconditional` & `upperValue_isLocalSolutionOn_unconditional`:
     derive both viscosity subsolution and supersolution properties of `ekLowerVal` and
     `ekUpperVal` directly from the exact DPP, ODE dynamics, Grönwall bounds, FTC along
     Carathéodory trajectories, and a finite open-cover Borel-measurable selector (compactness of
     control sets).

## References
* Existing key in `docs/references.bib`: `bardi1997`.
* Classical sources (pending BibTeX entries): Elliott–Kalton (1972), Evans–Souganidis (1984).
-/

@[expose] public section

set_option linter.style.longFile 2500

open Set Filter Topology

namespace OptimizationDynamics.Game.Differential.ElliottKaltonDPP

open OptimizationDynamics.DifferentialGame
open OptimizationDynamics.PDE.Viscosity.Multidim

/-! ### Part 1: Control splicing, time shifts, and non-anticipating strategy algebra -/

/-- Concatenate prefix control `u₁` on `(-∞, h)` with shifted continuation `u₂` on `[h, ∞)`. -/
noncomputable def spliceCtrl {X : Type*} (h : ℝ) (u₁ u₂ : ℝ → X) (s : ℝ) : X :=
  if s < h then u₁ s else u₂ (s - h)

/-- Time-shift a control signal left by `h`: `s ↦ u (s + h)`. -/
def shiftCtrl {X : Type*} (h : ℝ) (u : ℝ → X) (s : ℝ) : X :=
  u (s + h)

/-- Two signals agree on `[0, s)`. -/
def AgreeBefore {X : Type*} (s : ℝ) (u₁ u₂ : ℝ → X) : Prop :=
  ∀ r, 0 ≤ r → r < s → u₁ r = u₂ r

/-- **Elliott–Kalton non-anticipating (causal) strategy** mapping `U`-controls to `W`-controls.
-/
def IsNonant {U W : Type*} (β : (ℝ → U) → (ℝ → W)) : Prop :=
  ∀ s u₁ u₂, AgreeBefore s u₁ u₂ → AgreeBefore s (β u₁) (β u₂)

/-- `spliceCtrl` is closed under any admissible control set `S : Set X`. -/
theorem spliceCtrl_mem {X : Type*} {S : Set X} {h : ℝ} {u₁ u₂ : ℝ → X}
    (hu₁ : ∀ s, u₁ s ∈ S) (hu₂ : ∀ s, u₂ s ∈ S) :
    ∀ s, spliceCtrl h u₁ u₂ s ∈ S := fun s ↦ by
  dsimp [spliceCtrl]; split_ifs
  · exact hu₁ s
  · exact hu₂ (s - h)

/-- `shiftCtrl` preserves membership in any admissible control set `S : Set X`. -/
theorem shiftCtrl_mem {X : Type*} {S : Set X} {h : ℝ} {u : ℝ → X}
    (hu : ∀ s, u s ∈ S) : ∀ s, shiftCtrl h u s ∈ S := fun s ↦ hu (s + h)

/-- Exact prefix-agreement lemma for `spliceCtrl`. -/
theorem agreeBefore_spliceCtrl_of_agree {X : Type*} {h s : ℝ} {u₁ u₁' u₂ u₂' : ℝ → X}
    (h1 : AgreeBefore (min h s) u₁ u₁')
    (h2 : ∀ r, 0 ≤ r → h ≤ r → r < s → u₂ (r - h) = u₂' (r - h)) :
    AgreeBefore s (spliceCtrl h u₁ u₂) (spliceCtrl h u₁' u₂') := fun r hr0 hr ↦ by
  dsimp [spliceCtrl]; split_ifs with hrh
  · exact h1 r hr0 (lt_min hrh hr)
  · exact h2 r hr0 (le_of_not_gt hrh) hr

/-- **Exact `spliceCtrl` identity**: `spliceCtrl h u (shiftCtrl h u) = u`. -/
theorem spliceCtrl_shiftCtrl {X : Type*} (h : ℝ) (u : ℝ → X) :
    spliceCtrl h u (shiftCtrl h u) = u := by
  funext s; dsimp [spliceCtrl, shiftCtrl]; split_ifs
  · rfl
  · congr 1; ring

/-- **Non-anticipativity of freezing a prefix control**:
if `β` is non-anticipating, then for **any** fixed prefix `u₁` and `h ≥ 0`, the continuation
strategy `u₂ ↦ shiftCtrl h (β (spliceCtrl h u₁ u₂))` is **genuinely non-anticipating**! -/
@[main_result, folklore]
theorem freezePrefix_isNonant {U W : Type*} {β : (ℝ → U) → (ℝ → W)} (hβ : IsNonant β)
    {h : ℝ} (hh : 0 ≤ h) (u₁ : ℝ → U) :
    IsNonant (fun u₂ ↦ shiftCtrl h (β (spliceCtrl h u₁ u₂))) := by
  intro s u₂ u₂' hagree r hr0 hr
  dsimp [shiftCtrl]
  refine hβ (s + h) (spliceCtrl h u₁ u₂) (spliceCtrl h u₁ u₂') ?_ (r + h) (by linarith)
    (by linarith)
  refine agreeBefore_spliceCtrl_of_agree (fun q _ _ ↦ rfl) fun q _ hq1 hq2 ↦ ?_
  exact hagree (q - h) (by linarith) (by linarith)

/-- **Non-anticipativity of strategy splicing**:
given any non-anticipating prefix strategy `β₁` and any family of non-anticipating continuation
strategies `β₂ : H → (ℝ → U) → (ℝ → W)` indexed by a causal intermediate state `midState u`,
the spliced strategy
`u ↦ spliceCtrl h (β₁ u) (β₂ (midState u) (shiftCtrl h u))`
is **genuinely non-anticipating**! -/
@[main_result, folklore]
theorem spliceStrat_isNonant {H U W : Type*}
    {h : ℝ} (hh : 0 ≤ h) {β₁ : (ℝ → U) → (ℝ → W)} (hβ₁ : IsNonant β₁)
    {β₂ : H → (ℝ → U) → (ℝ → W)} (hβ₂ : ∀ x, IsNonant (β₂ x))
    {midState : (ℝ → U) → H}
    (hmid_causal : ∀ u₁ u₂, AgreeBefore h u₁ u₂ → midState u₁ = midState u₂) :
    IsNonant (fun u ↦ spliceCtrl h (β₁ u) (β₂ (midState u) (shiftCtrl h u))) := by
  intro s u₁ u₂ hagree r hr0 hr
  dsimp [spliceCtrl]; split_ifs with hrh
  · exact hβ₁ s u₁ u₂ hagree r hr0 hr
  · have hmh : midState u₁ = midState u₂ :=
      hmid_causal u₁ u₂ fun q hq0 hq ↦
        hagree q hq0 (lt_of_lt_of_le hq (le_trans (le_of_not_gt hrh) hr.le))
    rw [hmh]
    exact hβ₂ (midState u₂) (s - h) (shiftCtrl h u₁) (shiftCtrl h u₂)
      (fun q hq0 hq ↦ by
        dsimp [shiftCtrl]
        exact hagree (q + h) (by linarith) (by linarith))
      (r - h) (by linarith) (by linarith)

/-! ### Part 2: Controlled game cocycle flow & Unconditional Evans–Souganidis DPP -/

/-- Abstract causal controlled differential-game flow with additive running + terminal payoff on
any state space `H` and control sets `uSet ⊆ U`, `wSet ⊆ W`. -/
structure DiffGameFlow (H U W : Type*) where
  /-- Admissible control set for player 1. -/
  uSet : Set U
  /-- Admissible control set for player 2. -/
  wSet : Set W
  uSet_nonempty : uSet.Nonempty
  wSet_nonempty : wSet.Nonempty
  /-- Terminal state reached after remaining time `t` starting at `x` under controls `(u, w)`. -/
  state : ℝ → H → (ℝ → U) → (ℝ → W) → H
  /-- Running payoff integral accumulated over `[0, t)`. -/
  runCost : ℝ → H → (ℝ → U) → (ℝ → W) → ℝ
  /-- Terminal payoff `g(x)`. -/
  termCost : H → ℝ
  /-- Causality of `state`: depends only on controls strictly before `h`. -/
  state_causal : ∀ h x u₁ u₂ w₁ w₂,
    AgreeBefore h u₁ u₂ → AgreeBefore h w₁ w₂ → state h x u₁ w₁ = state h x u₂ w₂
  /-- Causality of `runCost`: depends only on controls strictly before `h`. -/
  runCost_causal : ∀ h x u₁ u₂ w₁ w₂,
    AgreeBefore h u₁ u₂ → AgreeBefore h w₁ w₂ → runCost h x u₁ w₁ = runCost h x u₂ w₂
  /-- Semigroup cocycle identity for `state`. -/
  state_add : ∀ {t h : ℝ}, 0 ≤ h → h ≤ t → ∀ x u w,
    state t x u w = state (t - h) (state h x u w) (shiftCtrl h u) (shiftCtrl h w)
  /-- Additivity of `runCost` along concatenated trajectories. -/
  runCost_add : ∀ {t h : ℝ}, 0 ≤ h → h ≤ t → ∀ x u w,
    runCost t x u w = runCost h x u w +
      runCost (t - h) (state h x u w) (shiftCtrl h u) (shiftCtrl h w)
  /-- Zero-time identity. -/
  state_zero : ∀ x u w, state 0 x u w = x
  runCost_zero : ∀ x u w, runCost 0 x u w = 0
  /-- Uniform boundedness of the total payoff on `[0, T]`. -/
  payoff_bdd : ∀ {t : ℝ}, 0 ≤ t → ∃ M : ℝ, ∀ x u w,
    (∀ s, u s ∈ uSet) → (∀ s, w s ∈ wSet) →
    |runCost t x u w + termCost (state t x u w)| ≤ M

namespace DiffGameFlow

variable {H U W : Type*} (G : DiffGameFlow H U W)

/-- Total payoff `J(t, x, u, w) = runCost t x u w + termCost (state t x u w)`. -/
def payoff (t : ℝ) (x : H) (u : ℝ → U) (w : ℝ → W) : ℝ :=
  G.runCost t x u w + G.termCost (G.state t x u w)

/-- Admissible `U`-control set `𝒰`. -/
def AdmU : Set (ℝ → U) := {u | ∀ s, u s ∈ G.uSet}

/-- Admissible `W`-control set `𝒱`. -/
def AdmW : Set (ℝ → W) := {w | ∀ s, w s ∈ G.wSet}

/-- Non-anticipating strategies for `W` reacting to `U`. -/
def NonantW : Set ((ℝ → U) → (ℝ → W)) :=
  {β | IsNonant β ∧ ∀ u ∈ G.AdmU, β u ∈ G.AdmW}

/-- Non-anticipating strategies for `U` reacting to `W`. -/
def NonantU : Set ((ℝ → W) → (ℝ → U)) :=
  {α | IsNonant α ∧ ∀ w ∈ G.AdmW, α w ∈ G.AdmU}

theorem admU_nonempty : G.AdmU.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := G.uSet_nonempty; exact ⟨fun _ ↦ u₀, fun _ ↦ hu₀⟩

theorem admW_nonempty : G.AdmW.Nonempty := by
  obtain ⟨w₀, hw₀⟩ := G.wSet_nonempty; exact ⟨fun _ ↦ w₀, fun _ ↦ hw₀⟩

theorem nonantW_nonempty : G.NonantW.Nonempty := by
  obtain ⟨w₀, hw₀⟩ := G.wSet_nonempty
  exact ⟨fun _ _ ↦ w₀, fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ hw₀⟩

theorem nonantU_nonempty : G.NonantU.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := G.uSet_nonempty
  exact ⟨fun _ _ ↦ u₀, fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ hu₀⟩

/-- **Upper value** (Player `u` plays first, Player `w` reacts via non-anticipating `β[u]`):
`V⁺(t, x) = sup_{u ∈ 𝒰} inf_{w ∈ 𝒱} ...` — matching `IsaacsViscosity.HasUpperIsaacsDPP`
convention: `V(t, x) = inf_{β ∈ Β} sup_{u ∈ 𝒰} J(t, x, u, β[u])`! -/
noncomputable def upperVal (t : ℝ) (x : H) : ℝ :=
  sInf ((fun β ↦ sSup ((fun u ↦ G.payoff t x u (β u)) '' G.AdmU)) '' G.NonantW)

/-- **Lower value** (Player `w` plays first, Player `u` reacts via non-anticipating `α[w]`):
`V⁻(t, x) = sup_{α ∈ 𝒜} inf_{w ∈ 𝒱} J(t, x, α[w], w)`! -/
noncomputable def lowerVal (t : ℝ) (x : H) : ℝ :=
  sSup ((fun α ↦ sInf ((fun w ↦ G.payoff t x (α w) w) '' G.AdmW)) '' G.NonantU)

/-- Exact cocycle payoff decomposition along any split `0 ≤ h ≤ t`. -/
theorem payoff_add {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : H) (u : ℝ → U) (w : ℝ → W) :
    G.payoff t x u w =
      G.runCost h x u w +
        G.payoff (t - h) (G.state h x u w) (shiftCtrl h u) (shiftCtrl h w) := by
  unfold payoff
  rw [G.runCost_add hh ht, G.state_add hh ht, add_assoc]

/-- Boundedness helper for `payoff` images. -/
theorem bdd_payoff_U {t : ℝ} (ht : 0 ≤ t) (x : H) (β : (ℝ → U) → (ℝ → W)) (hβ : β ∈ G.NonantW) :
    BddAbove ((fun u ↦ G.payoff t x u (β u)) '' G.AdmU) := by
  obtain ⟨M, hM⟩ := G.payoff_bdd ht
  refine ⟨M, ?_⟩; rintro _ ⟨u, hu, rfl⟩
  exact (le_abs_self _).trans (hM x u (β u) hu (hβ.2 u hu))

theorem bdd_payoff_W {t : ℝ} (ht : 0 ≤ t) (x : H) (α : (ℝ → W) → (ℝ → U)) (hα : α ∈ G.NonantU) :
    BddBelow ((fun w ↦ G.payoff t x (α w) w) '' G.AdmW) := by
  obtain ⟨M, hM⟩ := G.payoff_bdd ht
  refine ⟨-M, ?_⟩; rintro _ ⟨w, hw, rfl⟩
  dsimp only [payoff]
  linarith [(abs_le.mp (hM x (α w) w (hα.2 w hw) hw)).1]

theorem bdd_upper_outer {t : ℝ} (ht : 0 ≤ t) (x : H) :
    BddBelow ((fun β ↦ sSup ((fun u ↦ G.payoff t x u (β u)) '' G.AdmU)) '' G.NonantW) := by
  obtain ⟨M, hM⟩ := G.payoff_bdd ht
  obtain ⟨u₀, hu₀⟩ := G.admU_nonempty
  refine ⟨-M, ?_⟩; rintro _ ⟨β, hβ, rfl⟩
  have hlo : -M ≤ G.payoff t x u₀ (β u₀) := by
    dsimp only [payoff]
    linarith [(abs_le.mp (hM x u₀ (β u₀) hu₀ (hβ.2 u₀ hu₀))).1]
  exact hlo.trans (le_csSup (G.bdd_payoff_U ht x β hβ) ⟨u₀, hu₀, rfl⟩)

theorem bdd_lower_outer {t : ℝ} (ht : 0 ≤ t) (x : H) :
    BddAbove ((fun α ↦ sInf ((fun w ↦ G.payoff t x (α w) w) '' G.AdmW)) '' G.NonantU) := by
  obtain ⟨M, hM⟩ := G.payoff_bdd ht
  obtain ⟨w₀, hw₀⟩ := G.admW_nonempty
  refine ⟨M, ?_⟩; rintro _ ⟨α, hα, rfl⟩
  have hhi : G.payoff t x (α w₀) w₀ ≤ M :=
    (le_abs_self _).trans (hM x (α w₀) w₀ (hα.2 w₀ hw₀) hw₀)
  exact (csInf_le (G.bdd_payoff_W ht x α hα) ⟨w₀, hw₀, rfl⟩).trans hhi

/-- **Exact Evans–Souganidis (1984) Theorem 3.1 — Upper Value DPP (UNCONDITIONAL, ZERO `hdpp`!)**:
$$V^+(t, x) = \inf_{\beta \in \mathcal{B}} \sup_{u \in \mathcal{U}}
  \Big(\mathrm{runCost}(h, x, u, \beta[u]) + V^+(t - h, \mathrm{state}(h, x, u, \beta[u]))\Big)$$
for **all** `0 ≤ h ≤ t` and **all** `x ∈ H` ([bardi1997]). This differs from the textbook
finite-dimensional ODE statement by holding for abstract causal game flows on `H`. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.1 (Upper value DPP)" (relation := adapted)]
theorem upperVal_dpp_exact {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : H) :
    G.upperVal t x =
      sInf ((fun β ↦ sSup ((fun u ↦
        G.runCost h x u (β u) + G.upperVal (t - h) (G.state h x u (β u))) '' G.AdmU))
        '' G.NonantW) := by
  have ht0 : 0 ≤ t := hh.trans ht
  have hth0 : 0 ≤ t - h := sub_nonneg.mpr ht
  obtain ⟨M, hM⟩ := G.payoff_bdd ht0
  obtain ⟨M₁, hM₁⟩ := G.payoff_bdd hth0
  have hval_bd : ∀ y : H, |G.upperVal (t - h) y| ≤ M₁ := fun y ↦ by
    obtain ⟨β₀, hβ₀⟩ := G.nonantW_nonempty
    obtain ⟨u₀, hu₀⟩ := G.admU_nonempty
    have hhi : G.upperVal (t - h) y ≤ M₁ :=
      (csInf_le (G.bdd_upper_outer hth0 y) ⟨β₀, hβ₀, rfl⟩).trans
        (csSup_le (G.admU_nonempty.image _) fun _ ⟨u, hu, he⟩ ↦ by
          rw [← he]; exact (le_abs_self _).trans (hM₁ y u (β₀ u) hu (hβ₀.2 u hu)))
    have hlo : -M₁ ≤ G.upperVal (t - h) y :=
      le_csInf (G.nonantW_nonempty.image _) fun _ ⟨β, hβ, he⟩ ↦ by
        rw [← he]
        exact (by
            dsimp only [payoff]
            linarith [(abs_le.mp (hM₁ y u₀ (β u₀) hu₀ (hβ.2 u₀ hu₀))).1] :
          -M₁ ≤ G.payoff (t - h) y u₀ (β u₀)).trans
          (le_csSup (G.bdd_payoff_U hth0 y β hβ) ⟨u₀, hu₀, rfl⟩)
    exact abs_le.mpr ⟨hlo, hhi⟩
  apply le_antisymm
  · -- Direction `≤`: strategy splicing with `ε`-optimal continuations!
    refine le_csInf (G.nonantW_nonempty.image _) ?_
    rintro _ ⟨β₁, hβ₁, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    -- Choose an `ε`-optimal continuation strategy `β₂ y` for every intermediate state `y : H`:
    have hex : ∀ y : H, ∃ β ∈ G.NonantW,
        sSup ((fun u ↦ G.payoff (t - h) y u (β u)) '' G.AdmU) ≤
          G.upperVal (t - h) y + ε := fun y ↦ by
      have hlt : G.upperVal (t - h) y < G.upperVal (t - h) y + ε := by linarith
      obtain ⟨_, ⟨β, hβ, rfl⟩, hβ_lt⟩ := exists_lt_of_csInf_lt (G.nonantW_nonempty.image _) hlt
      exact ⟨β, hβ, hβ_lt.le⟩
    choose β₂ hβ₂_mem hβ₂_opt using hex
    let midState : (ℝ → U) → H := fun u ↦ G.state h x u (β₁ u)
    have hmid_causal : ∀ u₁ u₂, AgreeBefore h u₁ u₂ → midState u₁ = midState u₂ :=
      fun u₁ u₂ hu ↦ G.state_causal h x u₁ u₂ (β₁ u₁) (β₁ u₂) hu (hβ₁.1 h u₁ u₂ hu)
    let βsp : (ℝ → U) → (ℝ → W) :=
      fun u ↦ spliceCtrl h (β₁ u) (β₂ (midState u) (shiftCtrl h u))
    have hβsp_mem : βsp ∈ G.NonantW :=
      ⟨spliceStrat_isNonant hh hβ₁.1 (fun y ↦ (hβ₂_mem y).1) hmid_causal,
       fun u hu ↦ spliceCtrl_mem (hβ₁.2 u hu)
         ((hβ₂_mem (midState u)).2 (shiftCtrl h u) (shiftCtrl_mem hu))⟩
    have hle_sp : G.upperVal t x ≤
        sSup ((fun u ↦ G.payoff t x u (βsp u)) '' G.AdmU) :=
      csInf_le (G.bdd_upper_outer ht0 x) ⟨βsp, hβsp_mem, rfl⟩
    -- Bounding `sup_u J(t, x, u, βsp u)` by the RHS + ε:
    have hbdd_rhs : BddAbove ((fun u ↦
        G.runCost h x u (β₁ u) + G.upperVal (t - h) (G.state h x u (β₁ u))) '' G.AdmU) := by
      -- Since `G.payoff t x u (β₁ u) ≤ M`, `runCost` + `upperVal` is bounded above by `M + 2 M₁`!
      refine ⟨M + 2 * M₁, ?_⟩; rintro _ ⟨u, hu, rfl⟩
      have hpa := G.payoff_add hh ht x u (β₁ u)
      have h1 := (le_abs_self _).trans (hM x u (β₁ u) hu (hβ₁.2 u hu))
      have h2 := (abs_le.mp (hM₁ (G.state h x u (β₁ u)) (shiftCtrl h u) (shiftCtrl h (β₁ u))
        (shiftCtrl_mem hu) (shiftCtrl_mem (hβ₁.2 u hu)))).1
      have h3 := (abs_le.mp (hval_bd (G.state h x u (β₁ u)))).2
      dsimp only [payoff] at hpa
      linarith
    have hsup_le : sSup ((fun u ↦ G.payoff t x u (βsp u)) '' G.AdmU) ≤
        sSup ((fun u ↦
          G.runCost h x u (β₁ u) + G.upperVal (t - h) (G.state h x u (β₁ u))) '' G.AdmU) + ε := by
      refine csSup_le (G.admU_nonempty.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hagree_w : AgreeBefore h (βsp u) (β₁ u) := fun r _ hr ↦ by
        dsimp [βsp, spliceCtrl]; exact ite_eq_left hr
      have hst_eq : G.state h x u (βsp u) = G.state h x u (β₁ u) :=
        G.state_causal h x u u (βsp u) (β₁ u) (fun _ _ _ ↦ rfl) hagree_w
      have hrc_eq : G.runCost h x u (βsp u) = G.runCost h x u (β₁ u) :=
        G.runCost_causal h x u u (βsp u) (β₁ u) (fun _ _ _ ↦ rfl) hagree_w
      have hsh_ag : AgreeBefore (t - h) (shiftCtrl h (βsp u))
          (β₂ (midState u) (shiftCtrl h u)) := fun s hs0 _ ↦ by
        dsimp [shiftCtrl, βsp, spliceCtrl]
        rw [ite_eq_right (by linarith), show s + h - h = s by ring]
      have hpay_eq : G.payoff (t - h) (midState u) (shiftCtrl h u) (shiftCtrl h (βsp u)) =
          G.payoff (t - h) (midState u) (shiftCtrl h u) (β₂ (midState u) (shiftCtrl h u)) := by
        unfold payoff
        rw [G.runCost_causal (t - h) _ _ _ _ _ (fun _ _ _ ↦ rfl) hsh_ag,
            G.state_causal (t - h) _ _ _ _ _ (fun _ _ _ ↦ rfl) hsh_ag]
      dsimp only
      rw [G.payoff_add hh ht, hrc_eq, hst_eq, hpay_eq]
      have hcont : G.payoff (t - h) (midState u) (shiftCtrl h u)
            (β₂ (midState u) (shiftCtrl h u)) ≤
          G.upperVal (t - h) (midState u) + ε :=
        (le_csSup (G.bdd_payoff_U hth0 (midState u) (β₂ (midState u)) (hβ₂_mem (midState u)))
          ⟨shiftCtrl h u, shiftCtrl_mem hu, rfl⟩).trans (hβ₂_opt (midState u))
      have hterm := le_csSup hbdd_rhs ⟨u, hu, rfl⟩
      dsimp [midState] at hcont ⊢; linarith
    exact hle_sp.trans hsup_le
  · -- Direction `≥`: freezing the prefix control `u₁` on `[0, h)`!
    refine le_csInf (G.nonantW_nonempty.image _) ?_
    rintro _ ⟨β, hβ, rfl⟩
    refine le_trans ?_ (le_rfl)
    have hbdd_out : BddBelow ((fun β' ↦ sSup ((fun u ↦
        G.runCost h x u (β' u) + G.upperVal (t - h) (G.state h x u (β' u))) '' G.AdmU))
        '' G.NonantW) := by
      obtain ⟨u₀, hu₀⟩ := G.admU_nonempty
      refine ⟨-(M + 2 * M₁), ?_⟩; rintro _ ⟨β', hβ', rfl⟩
      have hbdd_in : BddAbove ((fun u ↦
          G.runCost h x u (β' u) + G.upperVal (t - h) (G.state h x u (β' u))) '' G.AdmU) := by
        refine ⟨M + 2 * M₁, ?_⟩; rintro _ ⟨u, hu, rfl⟩
        have hpa := G.payoff_add hh ht x u (β' u)
        have h1 := (le_abs_self _).trans (hM x u (β' u) hu (hβ'.2 u hu))
        have h2 := (abs_le.mp (hM₁ (G.state h x u (β' u)) (shiftCtrl h u) (shiftCtrl h (β' u))
          (shiftCtrl_mem hu) (shiftCtrl_mem (hβ'.2 u hu)))).1
        have h3 := (abs_le.mp (hval_bd (G.state h x u (β' u)))).2
        dsimp only [payoff] at hpa ⊢; linarith
      have hlo : -(M + 2 * M₁) ≤
          G.runCost h x u₀ (β' u₀) + G.upperVal (t - h) (G.state h x u₀ (β' u₀)) := by
        have hpa := G.payoff_add hh ht x u₀ (β' u₀)
        have h1 := (abs_le.mp (hM x u₀ (β' u₀) hu₀ (hβ'.2 u₀ hu₀))).1
        have h2 := (abs_le.mp (hM₁ (G.state h x u₀ (β' u₀)) (shiftCtrl h u₀) (shiftCtrl h (β' u₀))
          (shiftCtrl_mem hu₀) (shiftCtrl_mem (hβ'.2 u₀ hu₀)))).2
        have h3 := (abs_le.mp (hval_bd (G.state h x u₀ (β' u₀)))).1
        dsimp only [payoff] at hpa ⊢; linarith
      exact hlo.trans (le_csSup hbdd_in ⟨u₀, hu₀, rfl⟩)
    refine (csInf_le hbdd_out ⟨β, hβ, rfl⟩).trans ?_
    refine csSup_le (G.admU_nonempty.image _) ?_
    rintro _ ⟨u₁, hu₁, rfl⟩
    let βtilde : (ℝ → U) → (ℝ → W) := fun u₂ ↦ shiftCtrl h (β (spliceCtrl h u₁ u₂))
    have hβtilde_mem : βtilde ∈ G.NonantW :=
      ⟨freezePrefix_isNonant hβ.1 hh u₁,
       fun u₂ hu₂ ↦ shiftCtrl_mem (hβ.2 _ (spliceCtrl_mem hu₁ hu₂))⟩
    set y : H := G.state h x u₁ (β u₁)
    have hlow : G.upperVal (t - h) y ≤
        sSup ((fun u₂ ↦ G.payoff (t - h) y u₂ (βtilde u₂)) '' G.AdmU) :=
      csInf_le (G.bdd_upper_outer hth0 y) ⟨βtilde, hβtilde_mem, rfl⟩
    have hrun_le : G.runCost h x u₁ (β u₁) +
          sSup ((fun u₂ ↦ G.payoff (t - h) y u₂ (βtilde u₂)) '' G.AdmU) ≤
        sSup ((fun u ↦ G.payoff t x u (β u)) '' G.AdmU) := by
      have hsub : sSup ((fun u₂ ↦ G.payoff (t - h) y u₂ (βtilde u₂)) '' G.AdmU) ≤
          sSup ((fun u ↦ G.payoff t x u (β u)) '' G.AdmU) - G.runCost h x u₁ (β u₁) := by
        refine csSup_le (G.admU_nonempty.image _) ?_
        rintro _ ⟨u₂, hu₂, rfl⟩
        let u := spliceCtrl h u₁ u₂
        have hu_mem : u ∈ G.AdmU := spliceCtrl_mem hu₁ hu₂
        have hagree_u : AgreeBefore h u u₁ := fun r _ hr ↦ by
          dsimp [u, spliceCtrl]; exact ite_eq_left hr
        have hagree_w : AgreeBefore h (β u) (β u₁) := hβ.1 h u u₁ hagree_u
        have hrc_eq : G.runCost h x u (β u) = G.runCost h x u₁ (β u₁) :=
          G.runCost_causal h x u u₁ (β u) (β u₁) hagree_u hagree_w
        have hst_eq : G.state h x u (β u) = y :=
          G.state_causal h x u u₁ (β u) (β u₁) hagree_u hagree_w
        have hsh_ag : AgreeBefore (t - h) (shiftCtrl h u) u₂ := fun s hs0 _ ↦ by
          dsimp [shiftCtrl, u, spliceCtrl]
          rw [ite_eq_right (by linarith), show s + h - h = s by ring]
        have hpay_eq : G.payoff (t - h) y (shiftCtrl h u) (shiftCtrl h (β u)) =
            G.payoff (t - h) y u₂ (βtilde u₂) := by
          unfold payoff
          rw [G.runCost_causal (t - h) y _ _ _ _ hsh_ag (fun _ _ _ ↦ rfl),
              G.state_causal (t - h) y _ _ _ _ hsh_ag (fun _ _ _ ↦ rfl)]
        have hpay : G.runCost h x u₁ (β u₁) + G.payoff (t - h) y u₂ (βtilde u₂) =
            G.payoff t x u (β u) := by
          rw [G.payoff_add hh ht x u (β u), hrc_eq, hst_eq, hpay_eq]
        have hle := le_csSup (G.bdd_payoff_U ht0 x β hβ) ⟨u, hu_mem, rfl⟩
        linarith
      linarith
    linarith

/-- **Exact Evans–Souganidis (1984) Theorem 3.1 — Lower Value DPP (UNCONDITIONAL, ZERO `hdpp`!)**:
$$V^-(t, x) = \sup_{\alpha \in \mathcal{A}} \inf_{w \in \mathcal{W}}
  \Big(\mathrm{runCost}(h, x, \alpha[w], w) + V^-(t - h, \mathrm{state}(h, x, \alpha[w], w))\Big)$$
for **all** `0 ≤ h ≤ t` and **all** `x ∈ H`! (Proved by exact sign-flip duality `G.neg`!)
([bardi1997]; differs from the ODE statement via abstract causal game flows.) -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.1 (Lower value DPP)" (relation := adapted)]
theorem lowerVal_dpp_exact {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : H) :
    G.lowerVal t x =
      sSup ((fun α ↦ sInf ((fun w ↦
        G.runCost h x (α w) w + G.lowerVal (t - h) (G.state h x (α w) w)) '' G.AdmW))
        '' G.NonantU) := by
  have hsSup_neg_img : ∀ s : Set ℝ, sSup (Neg.neg '' s) = -sInf s := fun s ↦ by
    have : Neg.neg '' s = -s := by ext a; simp [Set.mem_neg]
    rw [this, Real.sSup_neg]
  have hsInf_neg_img : ∀ s : Set ℝ, sInf (Neg.neg '' s) = -sSup s := fun s ↦ by
    have : Neg.neg '' s = -s := by ext a; simp [Set.mem_neg]
    rw [this, Real.sInf_neg]
  let Gneg : DiffGameFlow H W U := {
    uSet := G.wSet
    wSet := G.uSet
    uSet_nonempty := G.wSet_nonempty
    wSet_nonempty := G.uSet_nonempty
    state := fun r y w u ↦ G.state r y u w
    runCost := fun r y w u ↦ -G.runCost r y u w
    termCost := fun y ↦ -G.termCost y
    state_causal := fun r y w₁ w₂ u₁ u₂ hw hu ↦ G.state_causal r y u₁ u₂ w₁ w₂ hu hw
    runCost_causal := fun r y w₁ w₂ u₁ u₂ hw hu ↦
      congrArg Neg.neg (G.runCost_causal r y u₁ u₂ w₁ w₂ hu hw)
    state_add := fun hh ht y w u ↦ G.state_add hh ht y u w
    runCost_add := fun hh ht y w u ↦ by
      have := G.runCost_add hh ht y u w; linarith
    state_zero := fun y w u ↦ G.state_zero y u w
    runCost_zero := fun y w u ↦ by simp [G.runCost_zero]
    payoff_bdd := fun ht ↦ by
      obtain ⟨M, hM⟩ := G.payoff_bdd ht
      refine ⟨M, fun y w u hw hu ↦ ?_⟩
      have := hM y u w hu hw
      rw [show -G.runCost _ y u w + -G.termCost (G.state _ y u w) =
        -(G.runCost _ y u w + G.termCost (G.state _ y u w)) by ring, abs_neg]
      exact this
  }
  have hneg_inner : ∀ r y (α : (ℝ → W) → (ℝ → U)),
      sSup ((fun w ↦ Gneg.payoff r y w (α w)) '' Gneg.AdmU) =
      -sInf ((fun w ↦ G.payoff r y (α w) w) '' G.AdmW) := fun r y α ↦ by
    have : (fun w ↦ Gneg.payoff r y w (α w)) '' Gneg.AdmU =
        Neg.neg '' ((fun w ↦ G.payoff r y (α w) w) '' G.AdmW) := by
      rw [Set.image_image]; ext a; simp only [Set.mem_image]
      constructor <;> rintro ⟨w, hw, rfl⟩ <;> exact ⟨w, hw, by dsimp [Gneg, payoff]; ring⟩
    rw [this, hsSup_neg_img]
  have hneg_eq : ∀ r y, Gneg.upperVal r y = -G.lowerVal r y := fun r y ↦ by
    unfold upperVal lowerVal
    have hset : ((fun β ↦ sSup ((fun w ↦ Gneg.payoff r y w (β w)) '' Gneg.AdmU)) ''
          Gneg.NonantW) =
        Neg.neg '' ((fun α ↦ sInf ((fun w ↦ G.payoff r y (α w) w) '' G.AdmW)) ''
          G.NonantU) := by
      rw [Set.image_image]; ext z; simp only [Set.mem_image]
      constructor
      · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, (hneg_inner r y α).symm⟩
      · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, hneg_inner r y α⟩
    rw [hset, hsInf_neg_img]
  have hdpp := Gneg.upperVal_dpp_exact hh ht x
  rw [hneg_eq t x] at hdpp
  have hinner_eq : ∀ α : (ℝ → W) → (ℝ → U),
      sSup ((fun w ↦ Gneg.runCost h x w (α w) +
        Gneg.upperVal (t - h) (Gneg.state h x w (α w))) '' Gneg.AdmU) =
      -sInf ((fun w ↦ G.runCost h x (α w) w +
        G.lowerVal (t - h) (G.state h x (α w) w)) '' G.AdmW) := fun α ↦ by
    have : (fun w ↦ Gneg.runCost h x w (α w) +
        Gneg.upperVal (t - h) (Gneg.state h x w (α w))) '' Gneg.AdmU =
      Neg.neg '' ((fun w ↦ G.runCost h x (α w) w +
        G.lowerVal (t - h) (G.state h x (α w) w)) '' G.AdmW) := by
      rw [Set.image_image]; ext a; simp only [Set.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by dsimp [Gneg]; rw [hneg_eq]; ring⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by dsimp [Gneg]; rw [hneg_eq]; ring⟩
    rw [this, hsSup_neg_img]
  have houter_eq : ((fun α ↦ sSup ((fun w ↦ Gneg.runCost h x w (α w) +
        Gneg.upperVal (t - h) (Gneg.state h x w (α w))) '' Gneg.AdmU)) '' Gneg.NonantW) =
      Neg.neg '' ((fun α ↦ sInf ((fun w ↦ G.runCost h x (α w) w +
        G.lowerVal (t - h) (G.state h x (α w) w)) '' G.AdmW)) '' G.NonantU) := by
    rw [Set.image_image]; ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, (hinner_eq α).symm⟩
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, hinner_eq α⟩
  rw [houter_eq, hsInf_neg_img] at hdpp
  linarith

end DiffGameFlow

/-! ### Part 3: Unconditional ODE Game Flow, Regularity & Isaacs Viscosity Solutions -/

open MeasureTheory
open scoped InnerProductSpace

/-- First-match selector from a finite list of `(value, open set)` pairs. -/
private noncomputable def pickFromList {U W : Type*} (u₀ : U) : List (U × Set W) → W → U
  | [], _ => u₀
  | (u, O) :: rest, w =>
    @ite _ (w ∈ O) (Classical.propDecidable _) u (pickFromList u₀ rest w)

private lemma pickFromList_mem {U W : Type*} {S : Set U} {u₀ : U} (hu₀ : u₀ ∈ S) :
    ∀ {ls : List (U × Set W)}, (∀ p ∈ ls, p.1 ∈ S) → ∀ w : W, pickFromList u₀ ls w ∈ S
  | [], _, _ => hu₀
  | (u, O) :: rest, hls, w => by
    dsimp [pickFromList]
    split_ifs
    · exact hls (u, O) (by simp)
    · exact pickFromList_mem hu₀ (fun p hp ↦ hls p (by simp [hp])) w

private lemma pickFromList_measurable {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
    (u₀ : U) :
    ∀ {ls : List (U × Set W)}, (∀ p ∈ ls, MeasurableSet p.2) → Measurable (pickFromList u₀ ls)
  | [], _ => measurable_const
  | (u, O) :: rest, hls => by
    classical
    change Measurable (fun w ↦ if w ∈ O then u else pickFromList u₀ rest w)
    exact Measurable.ite (hls (u, O) (by simp)) measurable_const
      (pickFromList_measurable u₀ fun p hp ↦ hls p (by simp [hp]))

private lemma pickFromList_spec {U W : Type*} {P : U → W → Prop} (u₀ : U) :
    ∀ {ls : List (U × Set W)}, (∀ p ∈ ls, ∀ w ∈ p.2, P p.1 w) →
      ∀ {w : W}, (∃ p ∈ ls, w ∈ p.2) → P (pickFromList u₀ ls w) w
  | [], _, _, ⟨_, h, _⟩ => by cases h
  | (u, O) :: rest, hls, w, ⟨p, hp, hwp⟩ => by
    dsimp [pickFromList]
    split_ifs with hO
    · exact hls (u, O) (by simp) w hO
    · have hp' : p ∈ rest := by
        rcases List.mem_cons.mp hp with rfl | hr
        · exact absurd hwp hO
        · exact hr
      exact pickFromList_spec u₀ (fun q hq ↦ hls q (by simp [hq])) ⟨p, hp', hwp⟩

/-- Existence of a Borel-measurable, finite-valued selector `σ : W → U` on a compact set `wSet`
whenever a pointwise property `P u w` is open in `w` for each chosen `u ∈ uSet`. -/
private lemma exists_measurable_selector_of_compact
    {U W : Type*} [MeasurableSpace U] [TopologicalSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] {uSet : Set U} {wSet : Set W}
    (hu_ne : uSet.Nonempty) (hw_compact : IsCompact wSet)
    {P : U → W → Prop}
    (hopen : ∀ w ∈ wSet, ∃ u ∈ uSet, ∃ O : Set W, IsOpen O ∧ w ∈ O ∧
      ∀ w' ∈ O ∩ wSet, P u w') :
    ∃ σ : W → U, Measurable σ ∧ (∀ w, σ w ∈ uSet) ∧ (∀ w ∈ wSet, P (σ w) w) := by
  classical
  choose uOf huOf OOf hO_open hw_memO hO_prop using hopen
  let Ucov : wSet → Set W := fun w ↦ OOf w.1 w.2
  have hcov_open : ∀ w : wSet, IsOpen (Ucov w) := fun w ↦ hO_open w.1 w.2
  have hcov : wSet ⊆ ⋃ w : wSet, Ucov w := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, hw_memO w hw⟩
  obtain ⟨fin, hfin⟩ := hw_compact.elim_finite_subcover Ucov hcov_open hcov
  let ls : List (U × Set W) := fin.toList.map fun w ↦ (uOf w.1 w.2, Ucov w)
  obtain ⟨u₀, hu₀⟩ := hu_ne
  refine ⟨pickFromList u₀ ls, ?_, ?_, ?_⟩
  · refine pickFromList_measurable u₀ ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
    exact (hcov_open w).measurableSet
  · refine pickFromList_mem hu₀ ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
    exact huOf w.1 w.2
  · intro w hw
    have hex : ∃ p ∈ ls, w ∈ p.2 := by
      have hw' : w ∈ ⋃ i ∈ fin, Ucov i := hfin hw
      obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hw'
      exact ⟨(uOf i.1 i.2, Ucov i), List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩, hwi⟩
    refine pickFromList_spec (P := fun u w' ↦ w' ∈ wSet → P u w') u₀ ?_ hex hw
    intro p hp w' hwO hw'
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact hO_prop i.1 i.2 w' ⟨hwO, hw'⟩

/-- **Autonomous two-player zero-sum differential game data** on an arbitrary complete real
inner-product space `H` with compact metric control spaces `uSet ⊆ U` (minimizer `u`) and
`wSet ⊆ W` (maximizer `w`), under the classical Evans–Souganidis (1984) / Bardi–Capuzzo-Dolcetta
(1997, Ch. VIII) bounded Lipschitz assumptions:
- Dynamics: `y(s) = x - ∫₀ˢ f(y(r), u(r), w(r)) dr`
- Payoff: `J(t, x, u, w) = ∫₀ᵗ L(y(s), u(s), w(s)) ds + g(y(t))`. -/
structure ODEGameData (H U W : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W] where
  /-- Admissible control set for player 1. -/
  uSet : Set U
  /-- Admissible control set for player 2. -/
  wSet : Set W
  uSet_ne : uSet.Nonempty
  wSet_ne : wSet.Nonempty
  uSet_compact : IsCompact uSet
  wSet_compact : IsCompact wSet
  /-- State dynamics vector field. -/
  f : H → U → W → H
  /-- Running cost function. -/
  L : H → U → W → ℝ
  /-- Terminal cost function. -/
  g : H → ℝ
  /-- Uniform norm bound on the dynamics `f`. -/
  M_f : ℝ
  /-- Lipschitz constant of the dynamics `f`. -/
  L_f : ℝ
  /-- Uniform norm bound on the running cost `L`. -/
  M_L : ℝ
  /-- Lipschitz constant of the running cost `L`. -/
  L_L : ℝ
  /-- Uniform norm bound on the terminal cost `g`. -/
  M_g : ℝ
  /-- Lipschitz constant of the terminal cost `g`. -/
  L_g : ℝ
  hMf : 0 ≤ M_f
  hLf : 0 ≤ L_f
  hML : 0 ≤ M_L
  hLL : 0 ≤ L_L
  hMg : 0 ≤ M_g
  hLg : 0 ≤ L_g
  hf_bd : ∀ x, ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f x u w‖ ≤ M_f
  hf_lip : ∀ x y, ∀ u ∈ uSet, ∀ w ∈ wSet, ‖f x u w - f y u w‖ ≤ L_f * ‖x - y‖
  hL_bd : ∀ x, ∀ u ∈ uSet, ∀ w ∈ wSet, |L x u w| ≤ M_L
  hL_lip : ∀ x y, ∀ u ∈ uSet, ∀ w ∈ wSet, |L x u w - L y u w| ≤ L_L * ‖x - y‖
  hg_bd : ∀ x, |g x| ≤ M_g
  hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖
  hf_cont : ∀ x, ContinuousOn (fun p : U × W ↦ f x p.1 p.2) (uSet ×ˢ wSet)
  hL_cont : ∀ x, ContinuousOn (fun p : U × W ↦ L x p.1 p.2) (uSet ×ˢ wSet)

namespace ODEGameData

variable {H U W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
  [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
  (G : ODEGameData H U W)

/-- Player-swapped negated game (swaps minimizer `U` and maximizer `W`, negates `L` and `g`)
used for exact duality between `ekLowerVal` and `ekUpperVal`. -/
def dual : ODEGameData H W U where
  uSet := G.wSet
  wSet := G.uSet
  uSet_ne := G.wSet_ne
  wSet_ne := G.uSet_ne
  uSet_compact := G.wSet_compact
  wSet_compact := G.uSet_compact
  f x w u := G.f x u w
  L x w u := -G.L x u w
  g x := -G.g x
  M_f := G.M_f
  L_f := G.L_f
  M_L := G.M_L
  L_L := G.L_L
  M_g := G.M_g
  L_g := G.L_g
  hMf := G.hMf
  hLf := G.hLf
  hML := G.hML
  hLL := G.hLL
  hMg := G.hMg
  hLg := G.hLg
  hf_bd x w hw u hu := G.hf_bd x u hu w hw
  hf_lip x y w hw u hu := G.hf_lip x y u hu w hw
  hL_bd x w hw u hu := by rw [abs_neg]; exact G.hL_bd x u hu w hw
  hL_lip x y w hw u hu := by
    rw [show -G.L x u w - -G.L y u w = -(G.L x u w - G.L y u w) by ring, abs_neg]
    exact G.hL_lip x y u hu w hw
  hg_bd x := by rw [abs_neg]; exact G.hg_bd x
  hg_lip x y := by
    rw [show -G.g x - -G.g y = -(G.g x - G.g y) by ring, abs_neg]
    exact G.hg_lip x y
  hf_cont x := (G.hf_cont x).comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
  hL_cont x := ((G.hL_cont x).comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩).neg

/-- Measurable admissible `U`-controls (player `u`, minimizer). -/
def AdmU : Set (ℝ → U) := {u | Measurable u ∧ ∀ s, u s ∈ G.uSet}

/-- Measurable admissible `W`-controls (player `w`, maximizer). -/
def AdmW : Set (ℝ → W) := {w | Measurable w ∧ ∀ s, w s ∈ G.wSet}

/-- Non-anticipating strategies for player `u` reacting to admissible `w ∈ G.AdmW`
(Bardi–Capuzzo-Dolcetta 1997, Ch. VIII, Def. 1.2). -/
def NonantU : Set ((ℝ → W) → (ℝ → U)) :=
  {β | (∀ s, ∀ w₁ ∈ G.AdmW, ∀ w₂ ∈ G.AdmW, AgreeBefore s w₁ w₂ → AgreeBefore s (β w₁) (β w₂)) ∧
    ∀ w ∈ G.AdmW, β w ∈ G.AdmU}

/-- Non-anticipating strategies for player `w` reacting to admissible `u ∈ G.AdmU`
(Bardi–Capuzzo-Dolcetta 1997, Ch. VIII, Def. 1.2). -/
def NonantW : Set ((ℝ → U) → (ℝ → W)) :=
  {α | (∀ s, ∀ u₁ ∈ G.AdmU, ∀ u₂ ∈ G.AdmU, AgreeBefore s u₁ u₂ → AgreeBefore s (α u₁) (α u₂)) ∧
    ∀ u ∈ G.AdmU, α u ∈ G.AdmW}

private lemma stronglyMeasurable_of_continuousOn_compact_prod
    {U W α : Type*} [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {su : Set U} (hsu : IsCompact su) {sw : Set W} (hsw : IsCompact sw)
    {φ : U × W → α} (hφ : ContinuousOn φ (su ×ˢ sw))
    {u : ℝ → U} (hum : Measurable u) (hus : ∀ r, u r ∈ su)
    {w : ℝ → W} (hwm : Measurable w) (hws : ∀ r, w r ∈ sw) :
    StronglyMeasurable (fun r ↦ φ (u r, w r)) := by
  have : TopologicalSpace.SeparableSpace su := hsu.isSeparable.separableSpace
  have : SecondCountableTopology su := UniformSpace.secondCountable_of_separable su
  have hcomp_range : IsCompact (φ '' (su ×ˢ sw)) := (hsu.prod hsw).image_of_continuousOn hφ
  have hsep : TopologicalSpace.IsSeparable (range fun r ↦ φ (u r, w r)) :=
    hcomp_range.isSeparable.mono (by rintro _ ⟨r, rfl⟩; exact ⟨(u r, w r), ⟨hus r, hws r⟩, rfl⟩)
  have hmeas_sub : Measurable (fun r ↦ ((⟨u r, hus r⟩, ⟨w r, hws r⟩) : su × sw)) :=
    hum.subtype_mk.prodMk hwm.subtype_mk
  have hcont_sub : Continuous (fun p : su × sw ↦ φ (p.1.1, p.2.1)) :=
    (continuousOn_iff_continuous_domRestrict.mp hφ).comp
      (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk fun p ↦ ⟨p.1.2, p.2.2⟩)
  have hmeas : Measurable (fun r ↦ φ (u r, w r)) := hcont_sub.measurable.comp hmeas_sub
  exact stronglyMeasurable_iff_measurable_separable.mpr ⟨hmeas, hsep⟩

private lemma aesm_f_comp (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ s, u s ∈ G.uSet) (hw : Measurable w ∧ ∀ s, w s ∈ G.wSet) :
    AEStronglyMeasurable (fun r ↦ -G.f x (u r) (w r)) volume := by
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  exact (stronglyMeasurable_of_continuousOn_compact_prod G.uSet_compact G.wSet_compact
    (G.hf_cont x).neg hu.1 hu.2 hw.1 hw.2).aestronglyMeasurable

private lemma aesm_L_comp (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ s, u s ∈ G.uSet) (hw : Measurable w ∧ ∀ s, w s ∈ G.wSet) :
    AEStronglyMeasurable (fun r ↦ G.L x (u r) (w r)) volume :=
  (stronglyMeasurable_of_continuousOn_compact_prod G.uSet_compact G.wSet_compact
    (G.hL_cont x) hu.1 hu.2 hw.1 hw.2).aestronglyMeasurable

/-- Underlying Carathéodory–Lipschitz ODE system on `[0, max 0 T]` for `y' = -f(y, u, w)`. -/
def toCarath (T : ℝ) : OptimalControl.ControlledCaratheodorySystem H (U × W) where
  f _ y p := -G.f y p.1 p.2
  a := 0
  b := max 0 T
  k _ := G.L_f
  g _ := G.M_f
  admissible _ := G.uSet ×ˢ G.wSet
  hab := le_max_left 0 T
  hk_int := integrableOn_const (by simp)
  hk_nn := Eventually.of_forall fun _ ↦ G.hLf
  hg_int := integrableOn_const (by simp)
  hf_meas x {p} hp := by
    let : MeasurableSpace H := borel H
    have : BorelSpace H := ⟨rfl⟩
    obtain ⟨u₀, hu₀⟩ := G.uSet_ne
    obtain ⟨w₀, hw₀⟩ := G.wSet_ne
    classical
    let S : Set ℝ := {r ∈ Icc 0 (max 0 T) | p r ∉ G.uSet ×ˢ G.wSet}
    have hS0 : volume S = 0 := by
      have hae : ∀ᵐ r ∂volume.restrict (Icc 0 (max 0 T)), p r ∈ G.uSet ×ˢ G.wSet := hp.2
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hae
      exact measure_mono_null (t := {r | ¬p r ∈ G.uSet ×ˢ G.wSet} ∩ Icc 0 (max 0 T))
        (fun r hr ↦ ⟨hr.2, hr.1⟩) hae
    let N : Set ℝ := toMeasurable volume S
    have hNm : MeasurableSet N := measurableSet_toMeasurable volume S
    have hN0 : volume N = 0 := by rw [measure_toMeasurable]; exact hS0
    let A : Set ℝ := Icc 0 (max 0 T) \ N
    have hAm : MeasurableSet A := measurableSet_Icc.diff hNm
    let p' : ℝ → U × W := fun r ↦ if r ∈ A then p r else (u₀, w₀)
    have hp'_m : Measurable p' := Measurable.ite hAm hp.1 measurable_const
    have hp'_mem : ∀ r, p' r ∈ G.uSet ×ˢ G.wSet := fun r ↦ by
      dsimp [p']
      split_ifs with hr
      · by_contra hn
        exact hr.2 (subset_toMeasurable volume S ⟨hr.1, hn⟩)
      · exact ⟨hu₀, hw₀⟩
    have hsm : StronglyMeasurable (fun r ↦ -G.f x (p' r).1 (p' r).2) :=
      stronglyMeasurable_of_continuousOn_compact_prod G.uSet_compact G.wSet_compact
        (G.hf_cont x).neg (measurable_fst.comp hp'_m) (fun r ↦ (hp'_mem r).1)
        (measurable_snd.comp hp'_m) (fun r ↦ (hp'_mem r).2)
    refine hsm.aestronglyMeasurable.congr ?_
    have hnotN : ∀ᵐ r ∂volume.restrict (Icc 0 (max 0 T)), r ∉ N :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hN0)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnotN] with r hrI hrN
    have hrA : r ∈ A := ⟨hrI, hrN⟩
    simp [p', hrA]
  hf_bound := Eventually.of_forall fun _ p hp ↦ by
    rw [norm_neg]; exact G.hf_bd 0 p.1 hp.1 p.2 hp.2
  hf_lip := Eventually.of_forall fun _ p hp x y ↦ by
    rw [show -G.f x p.1 p.2 - -G.f y p.1 p.2 = -(G.f x p.1 p.2 - G.f y p.1 p.2) by abel, norm_neg]
    exact G.hf_lip x y p.1 hp.1 p.2 hp.2

lemma adm_pair_of_mem {T : ℝ} {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ s, u s ∈ G.uSet) (hw : Measurable w ∧ ∀ s, w s ∈ G.wSet) :
    OptimalControl.IsOpenLoopAdmissible (G.toCarath T).admissible 0 (max 0 T)
      (fun r ↦ (u r, w r)) :=
  ⟨hu.1.prodMk hw.1, Eventually.of_forall fun r ↦ ⟨hu.2 r, hw.2 r⟩⟩

/-- Canonical ODE trajectory `y(s)` solving `y(s) = x - ∫₀ˢ f(y(r), u(r), w(r)) dr` on `[0, ∞)`
for any measurable admissible controls `(u, w)` (defined via `Classical.dite` so the flow is a
total function matching `DiffGameFlow`). -/
noncomputable def traj (x : H) (u : ℝ → U) (w : ℝ → W) (s : ℝ) : H :=
  @dite _ ((Measurable u ∧ ∀ r, u r ∈ G.uSet) ∧ (Measurable w ∧ ∀ r, w r ∈ G.wSet))
    (Classical.propDecidable _)
    (fun h ↦ (G.toCarath s).state x (G.adm_pair_of_mem h.1 h.2) (max 0 s))
    (fun _ ↦ x)

/-- Terminal state `state t x u w = traj x u w t`. -/
noncomputable def state (t : ℝ) (x : H) (u : ℝ → U) (w : ℝ → W) : H :=
  G.traj x u w t

/-- Running cost `∫₀ᵗ L(y(s), u(s), w(s)) ds`. -/
noncomputable def runCost (t : ℝ) (x : H) (u : ℝ → U) (w : ℝ → W) : ℝ :=
  ∫ s in (0 : ℝ)..t, G.L (G.traj x u w s) (u s) (w s)

/-- Coherence of `(G.toCarath T).state` across horizons `0 ≤ s ≤ T`. -/
private lemma traj_eq_carath {T s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    G.traj x u w s = (G.toCarath T).state x (G.adm_pair_of_mem hu hw) s := by
  have h1 : G.traj x u w s = (G.toCarath s).state x (G.adm_pair_of_mem hu hw) s := by
    dsimp [traj]
    rw [dite_eq_left (⟨hu, hw⟩ :
        (Measurable u ∧ ∀ r, u r ∈ G.uSet) ∧ (Measurable w ∧ ∀ r, w r ∈ G.wSet)),
      max_eq_right hs0]
  rw [h1]
  have hsub_ac : AbsolutelyContinuousOnInterval
      ((G.toCarath T).state x (G.adm_pair_of_mem hu hw)) 0 s :=
    ((G.toCarath T).state_absolutelyContinuousOnInterval x (G.adm_pair_of_mem hu hw)).mono
      (by
        change uIcc 0 s ⊆ uIcc 0 (max 0 T)
        rw [uIcc_of_le hs0, uIcc_of_le (le_max_left 0 T)]
        exact Icc_subset_Icc_right (hsT.trans (le_max_right 0 T)))
  have hder : ∀ᵐ r ∂volume.restrict (Icc 0 s),
      HasDerivAt ((G.toCarath T).state x (G.adm_pair_of_mem hu hw))
        ((G.toCarath s).f r ((G.toCarath T).state x (G.adm_pair_of_mem hu hw) r) (u r, w r)) r := by
    have hTder := (G.toCarath T).state_ae_hasDerivAt x (G.adm_pair_of_mem hu hw)
    exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (hsT.trans (le_max_right 0 T)))
      le_rfl) hTder
  have heq := (G.toCarath s).eqOn_state_of_ae_hasDerivAt x (G.adm_pair_of_mem hu hw)
    (by simpa [toCarath, max_eq_right hs0] using hsub_ac)
    (by simpa [toCarath, max_eq_right hs0] using hder)
    ((G.toCarath T).state_initial x (G.adm_pair_of_mem hu hw))
  exact (heq ⟨hs0, by dsimp [toCarath]; rw [max_eq_right hs0]⟩).symm

lemma continuousOn_traj {T : ℝ} (hT : 0 ≤ T) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    ContinuousOn (G.traj x u w) (Icc 0 T) := by
  have hc := (G.toCarath T).continuousOn_state x (G.adm_pair_of_mem hu hw)
  rw [show (G.toCarath T).a = 0 from rfl, show (G.toCarath T).b = T from max_eq_right hT] at hc
  exact hc.congr fun s hs ↦ G.traj_eq_carath hs.1 hs.2 x hu hw

lemma traj_eq_sub_integral {T s : ℝ} (hs : s ∈ Icc 0 T) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    G.traj x u w s = x - ∫ r in (0 : ℝ)..s, G.f (G.traj x u w r) (u r) (w r) := by
  have hT : 0 ≤ T := hs.1.trans hs.2
  rw [G.traj_eq_carath hs.1 hs.2 x hu hw]
  have he := (G.toCarath T).state_eq_add_intervalIntegral x (G.adm_pair_of_mem hu hw)
    ⟨hs.1, by dsimp [toCarath]; rw [max_eq_right hT]; exact hs.2⟩
  have he' : (G.toCarath T).state x (G.adm_pair_of_mem hu hw) s =
      x + ∫ r in (0 : ℝ)..s,
        -G.f ((G.toCarath T).state x (G.adm_pair_of_mem hu hw) r) (u r) (w r) := he
  rw [he', sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
  have hrs : r ∈ Ioc 0 s := uIoc_of_le hs.1 ▸ hr
  rw [G.traj_eq_carath hrs.1.le (hrs.2.trans hs.2) x hu hw]

lemma traj_ae_hasDerivAt {T : ℝ} (hT : 0 ≤ T) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (G.traj x u w) (-G.f (G.traj x u w s) (u s) (w s)) s := by
  have hder := (G.toCarath T).state_ae_hasDerivAt x (G.adm_pair_of_mem hu hw)
  rw [show (G.toCarath T).a = 0 from rfl, show (G.toCarath T).b = T from max_eq_right hT] at hder
  have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) ∧ s ≠ T :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hder, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hne] with s hs hsm ⟨hsne0, hsneT⟩
  have hIoo : s ∈ Ioo 0 T := ⟨lt_of_le_of_ne hsm.1 hsne0.symm, lt_of_le_of_ne hsm.2 hsneT⟩
  have hev : G.traj x u w =ᶠ[𝓝 s] (G.toCarath T).state x (G.adm_pair_of_mem hu hw) := by
    filter_upwards [Ioo_mem_nhds hIoo.1 hIoo.2] with r hr
    exact G.traj_eq_carath hr.1.le hr.2.le x hu hw
  have hval : G.traj x u w s = (G.toCarath T).state x (G.adm_pair_of_mem hu hw) s :=
    G.traj_eq_carath hsm.1 hsm.2 x hu hw
  exact (hs.congr_of_eventuallyEq hev).congr_deriv (by
    change -G.f ((G.toCarath T).state x (G.adm_pair_of_mem hu hw) s) (u s) (w s) =
      -G.f (G.traj x u w s) (u s) (w s)
    rw [hval])

lemma traj_disp_le {T s : ℝ} (hs : s ∈ Icc 0 T) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    ‖G.traj x u w s - x‖ ≤ G.M_f * s := by
  rw [G.traj_eq_sub_integral hs x hu hw,
    show x - (∫ r in (0 : ℝ)..s, G.f (G.traj x u w r) (u r) (w r)) - x =
      -∫ r in (0 : ℝ)..s, G.f (G.traj x u w r) (u r) (w r) by abel, norm_neg]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := G.M_f)
    (a := (0 : ℝ)) (b := s) (f := fun r ↦ G.f (G.traj x u w r) (u r) (w r))
    fun r _ ↦ G.hf_bd _ _ (hu.2 r) _ (hw.2 r)
  simpa [abs_of_nonneg hs.1] using hbd

lemma traj_lipschitz_t {T s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T)
    (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    ‖G.traj x u w s₁ - G.traj x u w s₂‖ ≤ G.M_f * |s₁ - s₂| := by
  have hT : 0 ≤ T := hs₁.1.trans hs₁.2
  have hint_all : IntegrableOn (fun r ↦ G.f (G.traj x u w r) (u r) (w r)) (Icc 0 T) volume := by
    have hcar := (G.toCarath T).isCaratheodoryLipschitzOn (G.adm_pair_of_mem hu hw)
    have h1 := hcar.integrableOn_comp
      ((G.toCarath T).continuousOn_state x (G.adm_pair_of_mem hu hw))
    rw [show (G.toCarath T).a = 0 from rfl, show (G.toCarath T).b = T from max_eq_right hT] at h1
    refine h1.neg.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    change -(-G.f ((G.toCarath T).state x (G.adm_pair_of_mem hu hw) r) (u r) (w r)) =
      G.f (G.traj x u w r) (u r) (w r)
    rw [neg_neg, G.traj_eq_carath hr.1 hr.2 x hu hw]
  have hi1 : IntervalIntegrable (fun r ↦ G.f (G.traj x u w r) (u r) (w r)) volume 0 s₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₁.1).mpr
      (hint_all.mono_set (Icc_subset_Icc_right hs₁.2))
  have hi2 : IntervalIntegrable (fun r ↦ G.f (G.traj x u w r) (u r) (w r)) volume s₁ s₂ := by
    by_cases hle : s₁ ≤ s₂
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
        (hint_all.mono_set (Icc_subset_Icc hs₁.1 hs₂.2))
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_not_ge hle)).mpr
        (hint_all.mono_set (Icc_subset_Icc hs₂.1 hs₁.2))).symm
  rw [G.traj_eq_sub_integral hs₁ x hu hw, G.traj_eq_sub_integral hs₂ x hu hw]
  have hdiff : (x - ∫ r in (0 : ℝ)..s₁, G.f (G.traj x u w r) (u r) (w r)) -
      (x - ∫ r in (0 : ℝ)..s₂, G.f (G.traj x u w r) (u r) (w r)) =
      ∫ r in s₁..s₂, G.f (G.traj x u w r) (u r) (w r) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [show (x - ∫ r in (0 : ℝ)..s₁, G.f (G.traj x u w r) (u r) (w r)) -
      (x - ∫ r in (0 : ℝ)..s₂, G.f (G.traj x u w r) (u r) (w r)) =
      (∫ r in (0 : ℝ)..s₂, G.f (G.traj x u w r) (u r) (w r)) -
        ∫ r in (0 : ℝ)..s₁, G.f (G.traj x u w r) (u r) (w r) by abel, ← hadj]; abel
  rw [hdiff]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := G.M_f)
    (a := s₁) (b := s₂) (f := fun r ↦ G.f (G.traj x u w r) (u r) (w r))
    fun r _ ↦ G.hf_bd _ _ (hu.2 r) _ (hw.2 r)
  simpa [abs_sub_comm] using hbd

/-- Grönwall stability of `traj` in the initial state `x`. -/
lemma traj_norm_sub_le {t : ℝ} (ht : 0 ≤ t) (x y : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    ‖G.traj x u w t - G.traj y u w t‖ ≤ Real.exp (G.L_f * t) * ‖x - y‖ := by
  rw [G.traj_eq_carath ht le_rfl x hu hw, G.traj_eq_carath ht le_rfl y hu hw]
  have hb := (G.toCarath t).controlToState_norm_sub_le x y
    (G.adm_pair_of_mem hu hw) (G.adm_pair_of_mem hu hw)
    ⟨ht, by dsimp [toCarath]; rw [max_eq_right ht]⟩
  simp only [show (G.toCarath t).a = 0 from rfl,
    show ∀ s, (G.toCarath t).k s = G.L_f from fun _ ↦ rfl,
    sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  exact hb.trans_eq (by ring)

/-- Running-cost integrability along any measurable admissible trajectory. -/
lemma integrableOn_runCost {t : ℝ} (ht : 0 ≤ t) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    IntegrableOn (fun s ↦ G.L (G.traj x u w s) (u s) (w s)) (Icc 0 t) volume := by
  have hmeas : AEStronglyMeasurable (fun s ↦ G.L (G.traj x u w s) (u s) (w s))
      (volume.restrict (Icc 0 t)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n : ℕ ↦ fun s : ℝ ↦
        G.L (G.traj x u w (min t ((Nat.floor (s * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1))))
          (u s) (w s))
      (g := fun s ↦ G.L (G.traj x u w s) (u s) (w s)) ?_ ?_
    · intro n
      let fl : ℝ → ℕ := fun s ↦ Nat.floor (s * ((n : ℝ) + 1))
      have hfl_m : Measurable fl := Nat.measurable_floor.comp (measurable_id.mul_const _)
      let K : ℕ := Nat.ceil (t * ((n : ℝ) + 1))
      let fn : ℕ → ℝ → ℝ := fun k s ↦
        G.L (G.traj x u w (min t ((k : ℝ) / ((n : ℝ) + 1)))) (u s) (w s)
      have hfn_aesm : ∀ k, AEStronglyMeasurable (fn k) (volume.restrict (Icc 0 t)) :=
        fun k ↦ (G.aesm_L_comp _ hu hw).restrict
      refine (Finset.aestronglyMeasurable_sum (Finset.range (K + 1)) fun k _ ↦
        (hfn_aesm k).indicator (hfl_m (measurableSet_singleton k))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hmem : fl s ∈ Finset.range (K + 1) := by
        refine Finset.mem_range.mpr ?_
        have h1 : s * ((n : ℝ) + 1) ≤ t * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hs.2 (by positivity)
        have h2 : fl s ≤ K := Nat.floor_le_of_le (h1.trans (Nat.le_ceil _))
        omega
      rw [Finset.sum_apply, Finset.sum_eq_single (fl s)]
      · simp [Set.indicator_of_mem, fn, fl]
      · intro k _ hne
        exact Set.indicator_of_notMem (show s ∉ fl ⁻¹' ({k} : Set ℕ) from fun h ↦ hne h.symm)
          (fn k)
      · intro hnot; exact absurd hmem hnot
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      have hpos : ∀ n : ℕ, 0 < ((n : ℝ) + 1) := fun n ↦ by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (G.L_L * G.M_f / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      let q := min t ((Nat.floor (s * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1))
      have hq_mem : q ∈ Icc 0 t :=
        ⟨le_min ht (div_nonneg (Nat.cast_nonneg _) (hpos n).le), min_le_left _ _⟩
      have hqs_le : q ≤ s := (min_le_right _ _).trans
        ((div_le_iff₀ (hpos n)).mpr (Nat.floor_le (mul_nonneg hs.1 (hpos n).le)))
      have hsq_lt : s - q ≤ 1 / ((n : ℝ) + 1) := by
        have hfl := Nat.lt_floor_add_one (s * ((n : ℝ) + 1))
        have hmin_eq : q = (Nat.floor (s * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1) :=
          min_eq_right ((div_le_iff₀ (hpos n)).mpr
            ((Nat.floor_le (mul_nonneg hs.1 (hpos n).le)).trans
              (mul_le_mul_of_nonneg_right hs.2 (hpos n).le)))
        rw [hmin_eq]
        have : (s - (Nat.floor (s * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) < 1 := by
          rw [sub_mul, div_mul_cancel₀ _ (hpos n).ne']; linarith
        exact ((lt_div_iff₀ (hpos n)).mpr (by linarith)).le
      calc |G.L (G.traj x u w q) (u s) (w s) - G.L (G.traj x u w s) (u s) (w s)|
          ≤ G.L_L * ‖G.traj x u w q - G.traj x u w s‖ := G.hL_lip _ _ _ (hu.2 s) _ (hw.2 s)
        _ ≤ G.L_L * (G.M_f * |q - s|) :=
            mul_le_mul_of_nonneg_left (G.traj_lipschitz_t hq_mem hs x hu hw) G.hLL
        _ = G.L_L * G.M_f * (s - q) := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqs_le)]; ring
        _ ≤ G.L_L * G.M_f * (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsq_lt (mul_nonneg G.hLL G.hMf)
        _ < ε := by
            rw [mul_one_div]
            refine (div_lt_iff₀ (hpos n)).mpr ?_
            have h1 : G.L_L * G.M_f / ε < (n : ℝ) + 1 :=
              lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
            have h2 := (div_lt_iff₀ hε).mp h1
            linarith
  refine (integrableOn_const (C := G.M_L) (by simp)).mono' hmeas ?_
  filter_upwards with s
  rw [Real.norm_eq_abs]; exact G.hL_bd _ _ (hu.2 s) _ (hw.2 s)

lemma intervalIntegrable_runCost {t : ℝ} (ht : 0 ≤ t) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : Measurable u ∧ ∀ r, u r ∈ G.uSet) (hw : Measurable w ∧ ∀ r, w r ∈ G.wSet) :
    IntervalIntegrable (fun s ↦ G.L (G.traj x u w s) (u s) (w s)) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (G.integrableOn_runCost ht x hu hw)

/-- Zero-time identities. -/
lemma state_zero (x : H) (u : ℝ → U) (w : ℝ → W) : G.state 0 x u w = x := by
  unfold state traj
  split_ifs with h
  · simpa [toCarath] using (G.toCarath 0).state_initial x (G.adm_pair_of_mem h.1 h.2)
  · rfl

lemma runCost_zero (x : H) (u : ℝ → U) (w : ℝ → W) : G.runCost 0 x u w = 0 := by
  simp [runCost]

/-- Causality of `traj` on `[0, h]` whenever controls agree on `[0, h)`. -/
lemma traj_causal {h s : ℝ} (hs : s ∈ Icc 0 h) (x : H) {u₁ u₂ : ℝ → U} {w₁ w₂ : ℝ → W}
    (hu₁ : u₁ ∈ G.AdmU) (hu₂ : u₂ ∈ G.AdmU) (hw₁ : w₁ ∈ G.AdmW) (hw₂ : w₂ ∈ G.AdmW)
    (hagu : AgreeBefore h u₁ u₂) (hagw : AgreeBefore h w₁ w₂) :
    G.traj x u₁ w₁ s = G.traj x u₂ w₂ s := by
  have hh : 0 ≤ h := hs.1.trans hs.2
  rw [G.traj_eq_carath hs.1 hs.2 x hu₁ hw₁, G.traj_eq_carath hs.1 hs.2 x hu₂ hw₂]
  have hb := (G.toCarath h).controlToState_norm_sub_le x x
    (G.adm_pair_of_mem hu₁ hw₁) (G.adm_pair_of_mem hu₂ hw₂)
    ⟨hs.1, by dsimp [toCarath]; rw [max_eq_right hh]; exact hs.2⟩
  have hzero : (∫ r in (0 : ℝ)..s,
      ‖(G.toCarath h).f r ((G.toCarath h).state x (G.adm_pair_of_mem hu₂ hw₂) r) (u₁ r, w₁ r) -
       (G.toCarath h).f r ((G.toCarath h).state x (G.adm_pair_of_mem hu₂ hw₂) r) (u₂ r, w₂ r)‖)
      = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton h)] with r hrne hrm
    have hrs : r ∈ Ioc 0 s := uIoc_of_le hs.1 ▸ hrm
    have hrlt : r < h := lt_of_le_of_ne (hrs.2.trans hs.2) hrne
    rw [hagu r hrs.1.le hrlt, hagw r hrs.1.le hrlt, sub_self, norm_zero]
  dsimp [toCarath] at hb hzero
  rw [sub_self, norm_zero, hzero, add_zero, zero_mul, norm_le_zero_iff] at hb
  exact sub_eq_zero.mp hb

lemma state_causal {h : ℝ} (hh : 0 ≤ h) (x : H) {u₁ u₂ : ℝ → U} {w₁ w₂ : ℝ → W}
    (hu₁ : u₁ ∈ G.AdmU) (hu₂ : u₂ ∈ G.AdmU) (hw₁ : w₁ ∈ G.AdmW) (hw₂ : w₂ ∈ G.AdmW)
    (hagu : AgreeBefore h u₁ u₂) (hagw : AgreeBefore h w₁ w₂) :
    G.state h x u₁ w₁ = G.state h x u₂ w₂ :=
  G.traj_causal ⟨hh, le_rfl⟩ x hu₁ hu₂ hw₁ hw₂ hagu hagw

lemma runCost_causal {h : ℝ} (hh : 0 ≤ h) (x : H) {u₁ u₂ : ℝ → U} {w₁ w₂ : ℝ → W}
    (hu₁ : u₁ ∈ G.AdmU) (hu₂ : u₂ ∈ G.AdmU) (hw₁ : w₁ ∈ G.AdmW) (hw₂ : w₂ ∈ G.AdmW)
    (hagu : AgreeBefore h u₁ u₂) (hagw : AgreeBefore h w₁ w₂) :
    G.runCost h x u₁ w₁ = G.runCost h x u₂ w₂ := by
  unfold runCost
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton h)] with r hrne hrm
  have hrh : r ∈ Ioc 0 h := uIoc_of_le hh ▸ hrm
  have hrlt : r < h := lt_of_le_of_ne hrh.2 hrne
  rw [G.traj_causal ⟨hrh.1.le, hrh.2⟩ x hu₁ hu₂ hw₁ hw₂ hagu hagw,
    hagu r hrh.1.le hrlt, hagw r hrh.1.le hrlt]

/-- Exact semigroup cocycle identity for `traj` and `state`. -/
lemma traj_shift_eq {t h r : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (hr : r ∈ Icc 0 (t - h))
    (x : H) {u : ℝ → U} {w : ℝ → W} (hu : u ∈ G.AdmU) (hw : w ∈ G.AdmW) :
    G.traj x u w (r + h) = G.traj (G.state h x u w) (shiftCtrl h u) (shiftCtrl h w) r := by
  have hth : 0 ≤ t - h := sub_nonneg.mpr ht
  have ht0 : 0 ≤ t := hh.trans ht
  have hush : shiftCtrl h u ∈ G.AdmU := ⟨hu.1.comp (measurable_id.add_const h), shiftCtrl_mem hu.2⟩
  have hwsh : shiftCtrl h w ∈ G.AdmW := ⟨hw.1.comp (measurable_id.add_const h), shiftCtrl_mem hw.2⟩
  let z : ℝ → H := fun q ↦ G.traj x u w (q + h)
  have hz_ac : AbsolutelyContinuousOnInterval z 0 (t - h) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨G.M_f, G.hMf⟩) fun q₁ hq₁ q₂ hq₂ ↦ ?_)
      |>.absolutelyContinuousOnInterval
    rw [uIcc_of_le hth] at hq₁ hq₂
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    have hq1' : q₁ + h ∈ Icc 0 t := ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩
    have hq2' : q₂ + h ∈ Icc 0 t := ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩
    have := G.traj_lipschitz_t hq1' hq2' x hu hw
    change ‖G.traj x u w (q₁ + h) - G.traj x u w (q₂ + h)‖ ≤ G.M_f * |q₁ - q₂|
    simpa [add_sub_add_right_eq_sub] using this
  have hz_der : ∀ᵐ q ∂volume.restrict (Icc 0 (t - h)),
      HasDerivAt z ((G.toCarath (t - h)).f q (z q) (shiftCtrl h u q, shiftCtrl h w q)) q := by
    have hder := G.traj_ae_hasDerivAt ht0 x hu hw
    have hder_ae : ∀ᵐ s ∂volume, s ∈ Icc 0 t →
        HasDerivAt (G.traj x u w) (-G.f (G.traj x u w s) (u s) (w s)) s :=
      (ae_restrict_iff' measurableSet_Icc).mp hder
    have hsh_ae : ∀ᵐ q ∂volume, (q + h) ∈ Icc 0 t →
        HasDerivAt (G.traj x u w) (-G.f (G.traj x u w (q + h)) (u (q + h)) (w (q + h))) (q + h) :=
      (MeasureTheory.measurePreserving_add_right volume h).quasiMeasurePreserving.ae hder_ae
    filter_upwards [ae_restrict_of_ae hsh_ae, ae_restrict_mem measurableSet_Icc] with q hq hqm
    have hmem : q + h ∈ Icc 0 t := ⟨by linarith [hqm.1], by linarith [hqm.2]⟩
    exact (HasDerivAt.scomp q (hq hmem) ((hasDerivAt_id q).add_const h)).congr_deriv (by
      simp [one_smul]; rfl)
  have heq := (G.toCarath (t - h)).eqOn_state_of_ae_hasDerivAt (G.state h x u w)
    (G.adm_pair_of_mem hush hwsh)
    (by simpa [toCarath, max_eq_right hth] using hz_ac)
    (by simpa [toCarath, max_eq_right hth] using hz_der)
    (by dsimp [z, state]; change G.traj x u w (0 + h) = G.traj x u w h; rw [zero_add])
  rw [G.traj_eq_carath hr.1 hr.2 (G.state h x u w) hush hwsh]
  exact heq ⟨hr.1, by dsimp [toCarath]; rw [max_eq_right hth]; exact hr.2⟩

lemma state_add {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : u ∈ G.AdmU) (hw : w ∈ G.AdmW) :
    G.state t x u w = G.state (t - h) (G.state h x u w) (shiftCtrl h u) (shiftCtrl h w) := by
  have := G.traj_shift_eq hh ht ⟨sub_nonneg.mpr ht, le_rfl⟩ x hu hw
  simpa [state, sub_add_cancel] using this

lemma runCost_add {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : u ∈ G.AdmU) (hw : w ∈ G.AdmW) :
    G.runCost t x u w = G.runCost h x u w +
      G.runCost (t - h) (G.state h x u w) (shiftCtrl h u) (shiftCtrl h w) := by
  have ht0 : 0 ≤ t := hh.trans ht
  have hth : 0 ≤ t - h := sub_nonneg.mpr ht
  have hint_all := G.integrableOn_runCost ht0 x hu hw
  have hi1 : IntervalIntegrable (fun s ↦ G.L (G.traj x u w s) (u s) (w s)) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
      (hint_all.mono_set (Icc_subset_Icc_right ht))
  have hi2 : IntervalIntegrable (fun s ↦ G.L (G.traj x u w s) (u s) (w s)) volume h t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (hint_all.mono_set (Icc_subset_Icc_left hh))
  unfold runCost
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s ↦ G.L (G.traj x u w s) (u s) (w s)) h (a := 0) (b := t - h)
  rw [zero_add, sub_add_cancel] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
  have hrm : r ∈ Ioc 0 (t - h) := uIoc_of_le hth ▸ hr
  rw [G.traj_shift_eq hh ht ⟨hrm.1.le, hrm.2⟩ x hu hw]
  rfl

/-- Total payoff `J(t, x, u, w) = runCost + g(state)`. -/
noncomputable def payoff (t : ℝ) (x : H) (u : ℝ → U) (w : ℝ → W) : ℝ :=
  G.runCost t x u w + G.g (G.state t x u w)

lemma payoff_add {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : u ∈ G.AdmU) (hw : w ∈ G.AdmW) :
    G.payoff t x u w = G.runCost h x u w +
      G.payoff (t - h) (G.state h x u w) (shiftCtrl h u) (shiftCtrl h w) := by
  unfold payoff
  rw [G.runCost_add hh ht x hu hw, G.state_add hh ht x hu hw, add_assoc]

lemma payoff_abs_le {t : ℝ} (ht : 0 ≤ t) (x : H) {u : ℝ → U} {w : ℝ → W}
    (hu : u ∈ G.AdmU) (hw : w ∈ G.AdmW) :
    |G.payoff t x u w| ≤ G.M_L * t + G.M_g := by
  unfold payoff runCost
  have hrc : |∫ s in (0 : ℝ)..t, G.L (G.traj x u w s) (u s) (w s)| ≤ G.M_L * t := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := G.M_L)
      (a := (0 : ℝ)) (b := t) (f := fun s ↦ G.L (G.traj x u w s) (u s) (w s))
      fun s _ ↦ by rw [Real.norm_eq_abs]; exact G.hL_bd _ _ (hu.2 s) _ (hw.2 s)
    simpa [Real.norm_eq_abs, abs_of_nonneg ht] using hbd
  calc |(∫ s in (0 : ℝ)..t, G.L (G.traj x u w s) (u s) (w s)) + G.g (G.state t x u w)|
      ≤ |∫ s in (0 : ℝ)..t, G.L (G.traj x u w s) (u s) (w s)| + |G.g (G.state t x u w)| :=
        abs_add_le _ _
    _ ≤ G.M_L * t + G.M_g := add_le_add hrc (G.hg_bd _)

/-- **Grönwall–Lipschitz bound on the payoff** `J(t, x, u, w)` in `x`. -/
lemma payoff_sub_abs_le {t : ℝ} (ht : 0 ≤ t) (x y : H) {u : ℝ → U} {w : ℝ → W}
    (hu : u ∈ G.AdmU) (hw : w ∈ G.AdmW) :
    |G.payoff t x u w - G.payoff t y u w| ≤
      (G.L_L * t + G.L_g) * Real.exp (G.L_f * t) * ‖x - y‖ := by
  unfold payoff runCost
  have h1 := G.intervalIntegrable_runCost ht x hu hw
  have h2 := G.intervalIntegrable_runCost ht y hu hw
  have hsub : (∫ s in (0 : ℝ)..t, G.L (G.traj x u w s) (u s) (w s)) -
      (∫ s in (0 : ℝ)..t, G.L (G.traj y u w s) (u s) (w s)) =
      ∫ s in (0 : ℝ)..t, (G.L (G.traj x u w s) (u s) (w s) - G.L (G.traj y u w s) (u s) (w s)) :=
    (intervalIntegral.integral_sub h1 h2).symm
  have hrc : |(∫ s in (0 : ℝ)..t, G.L (G.traj x u w s) (u s) (w s)) -
      (∫ s in (0 : ℝ)..t, G.L (G.traj y u w s) (u s) (w s))| ≤
      G.L_L * Real.exp (G.L_f * t) * ‖x - y‖ * t := by
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := G.L_L * Real.exp (G.L_f * t) * ‖x - y‖) (a := (0 : ℝ)) (b := t)
      (f := fun s ↦ G.L (G.traj x u w s) (u s) (w s) - G.L (G.traj y u w s) (u s) (w s))
      fun s hs ↦ by
        have hs' : s ∈ Icc 0 t := by rw [uIoc_of_le ht] at hs; exact ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs]
        calc |G.L (G.traj x u w s) (u s) (w s) - G.L (G.traj y u w s) (u s) (w s)|
            ≤ G.L_L * ‖G.traj x u w s - G.traj y u w s‖ := G.hL_lip _ _ _ (hu.2 s) _ (hw.2 s)
          _ ≤ G.L_L * (Real.exp (G.L_f * s) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (G.traj_norm_sub_le hs'.1 x y hu hw) G.hLL
          _ ≤ G.L_L * (Real.exp (G.L_f * t) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs'.2 G.hLf)) (norm_nonneg _))
                G.hLL
          _ = G.L_L * Real.exp (G.L_f * t) * ‖x - y‖ := by ring
    simpa [Real.norm_eq_abs, abs_of_nonneg ht] using hbd
  have hterm : |G.g (G.state t x u w) - G.g (G.state t y u w)| ≤
      G.L_g * Real.exp (G.L_f * t) * ‖x - y‖ := by
    calc |G.g (G.state t x u w) - G.g (G.state t y u w)|
        ≤ G.L_g * ‖G.traj x u w t - G.traj y u w t‖ := G.hg_lip _ _
      _ ≤ G.L_g * (Real.exp (G.L_f * t) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (G.traj_norm_sub_le ht x y hu hw) G.hLg
      _ = G.L_g * Real.exp (G.L_f * t) * ‖x - y‖ := by ring
  calc |((∫ s in (0 : ℝ)..t, G.L (G.traj x u w s) (u s) (w s)) + G.g (G.state t x u w)) -
        ((∫ s in (0 : ℝ)..t, G.L (G.traj y u w s) (u s) (w s)) + G.g (G.state t y u w))|
      = |((∫ s in (0 : ℝ)..t, G.L (G.traj x u w s) (u s) (w s)) -
          (∫ s in (0 : ℝ)..t, G.L (G.traj y u w s) (u s) (w s))) +
         (G.g (G.state t x u w) - G.g (G.state t y u w))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ G.L_L * Real.exp (G.L_f * t) * ‖x - y‖ * t +
        G.L_g * Real.exp (G.L_f * t) * ‖x - y‖ := add_le_add hrc hterm
    _ = (G.L_L * t + G.L_g) * Real.exp (G.L_f * t) * ‖x - y‖ := by ring

lemma admU_nonempty : G.AdmU.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := G.uSet_ne; exact ⟨fun _ ↦ u₀, measurable_const, fun _ ↦ hu₀⟩

lemma admW_nonempty : G.AdmW.Nonempty := by
  obtain ⟨w₀, hw₀⟩ := G.wSet_ne; exact ⟨fun _ ↦ w₀, measurable_const, fun _ ↦ hw₀⟩

lemma nonantU_nonempty : G.NonantU.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := G.uSet_ne
  exact ⟨fun _ _ ↦ u₀, fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ ⟨measurable_const, fun _ ↦ hu₀⟩⟩

lemma nonantW_nonempty : G.NonantW.Nonempty := by
  obtain ⟨w₀, hw₀⟩ := G.wSet_ne
  exact ⟨fun _ _ ↦ w₀, fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ ⟨measurable_const, fun _ ↦ hw₀⟩⟩

/-- **Elliott–Kalton lower value** (player `u` minimizes via non-anticipating `β[w]`,
player `w` maximizes):
`V⁻(t, x) = inf_{β ∈ NonantU} sup_{w ∈ AdmW} J(t, x, β[w], w)`.
Matches Bardi–Capuzzo-Dolcetta (1997) Ch. VIII and `IsaacsViscosity.forwardLowerIsaacs`. -/
noncomputable def ekLowerVal (t : ℝ) (x : H) : ℝ :=
  sInf ((fun β ↦ sSup ((fun w ↦ G.payoff t x (β w) w) '' G.AdmW)) '' G.NonantU)

/-- **Elliott–Kalton upper value** (player `w` maximizes via non-anticipating `α[u]`,
player `u` minimizes):
`V⁺(t, x) = sup_{α ∈ NonantW} inf_{u ∈ AdmU} J(t, x, u, α[u])`.
Matches Bardi–Capuzzo-Dolcetta (1997) Ch. VIII and `IsaacsViscosity.forwardUpperIsaacs`. -/
noncomputable def ekUpperVal (t : ℝ) (x : H) : ℝ :=
  sSup ((fun α ↦ sInf ((fun u ↦ G.payoff t x u (α u)) '' G.AdmU)) '' G.NonantW)

private lemma bdd_payoff_W {t : ℝ} (ht : 0 ≤ t) (x : H)
    {β : (ℝ → W) → (ℝ → U)} (hβ : β ∈ G.NonantU) :
    BddAbove ((fun w ↦ G.payoff t x (β w) w) '' G.AdmW) := by
  refine ⟨G.M_L * t + G.M_g, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (le_abs_self _).trans (G.payoff_abs_le ht x (hβ.2 w hw) hw)

private lemma bdd_lower_outer {t : ℝ} (ht : 0 ≤ t) (x : H) :
    BddBelow ((fun β ↦ sSup ((fun w ↦ G.payoff t x (β w) w) '' G.AdmW)) '' G.NonantU) := by
  obtain ⟨w₀, hw₀⟩ := G.admW_nonempty
  refine ⟨-(G.M_L * t + G.M_g), ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  have hlo : -(G.M_L * t + G.M_g) ≤ G.payoff t x (β w₀) w₀ :=
    (abs_le.mp (G.payoff_abs_le ht x (hβ.2 w₀ hw₀) hw₀)).1
  exact hlo.trans (le_csSup (G.bdd_payoff_W ht x hβ) ⟨w₀, hw₀, rfl⟩)

lemma ekLowerVal_abs_le {t : ℝ} (ht : 0 ≤ t) (x : H) :
    |G.ekLowerVal t x| ≤ G.M_L * t + G.M_g := by
  obtain ⟨β₀, hβ₀⟩ := G.nonantU_nonempty
  obtain ⟨w₀, hw₀⟩ := G.admW_nonempty
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_csInf (G.nonantU_nonempty.image _) ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact (abs_le.mp (G.payoff_abs_le ht x (hβ.2 w₀ hw₀) hw₀)).1.trans
      (le_csSup (G.bdd_payoff_W ht x hβ) ⟨w₀, hw₀, rfl⟩)
  · refine (csInf_le (G.bdd_lower_outer ht x) ⟨β₀, hβ₀, rfl⟩).trans ?_
    refine csSup_le (G.admW_nonempty.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (le_abs_self _).trans (G.payoff_abs_le ht x (hβ₀.2 w hw) hw)

private lemma dual_traj (r : ℝ) (y : H) (u : ℝ → U) (w : ℝ → W) :
    G.dual.traj y w u r = G.traj y u w r := by
  unfold traj
  split_ifs with h' h h
  · by_cases hr : 0 ≤ r
    · have heq := (G.toCarath r).eqOn_state_of_ae_hasDerivAt y (G.adm_pair_of_mem h.1 h.2)
        ((G.dual.toCarath r).state_absolutelyContinuousOnInterval y
          (G.dual.adm_pair_of_mem h'.1 h'.2))
        ((G.dual.toCarath r).state_ae_hasDerivAt y (G.dual.adm_pair_of_mem h'.1 h'.2))
        ((G.dual.toCarath r).state_initial y (G.dual.adm_pair_of_mem h'.1 h'.2))
      exact heq ⟨le_max_left 0 r, le_rfl⟩
    · have hrm : max 0 r = 0 := max_eq_left (le_of_not_ge hr)
      rw [hrm]
      exact ((G.dual.toCarath r).state_initial y (G.dual.adm_pair_of_mem h'.1 h'.2)).trans
        ((G.toCarath r).state_initial y (G.adm_pair_of_mem h.1 h.2)).symm
  · exact absurd ⟨h'.2, h'.1⟩ h
  · exact absurd ⟨h.2, h.1⟩ h'
  · rfl

/-- **Exact duality**: `G.dual.ekLowerVal t x = -G.ekUpperVal t x`. -/
lemma dual_ekLowerVal_eq_neg {t : ℝ} (_ht : 0 ≤ t) (x : H) :
    G.dual.ekLowerVal t x = -G.ekUpperVal t x := by
  have hsSup_neg_img : ∀ s : Set ℝ, sSup (Neg.neg '' s) = -sInf s := fun s ↦ by
    have : Neg.neg '' s = -s := by ext a; simp [Set.mem_neg]
    rw [this, Real.sSup_neg]
  have hsInf_neg_img : ∀ s : Set ℝ, sInf (Neg.neg '' s) = -sSup s := fun s ↦ by
    have : Neg.neg '' s = -s := by ext a; simp [Set.mem_neg]
    rw [this, Real.sInf_neg]
  have hdual_pay : ∀ r y u w, G.dual.payoff r y w u = -G.payoff r y u w := fun r y u w ↦ by
    unfold payoff runCost state
    change (∫ s in (0 : ℝ)..r, -G.L (G.dual.traj y w u s) (u s) (w s)) +
        (-G.g (G.dual.traj y w u r)) =
      -((∫ s in (0 : ℝ)..r, G.L (G.traj y u w s) (u s) (w s)) + G.g (G.traj y u w r))
    simp only [G.dual_traj, intervalIntegral.integral_neg]; ring
  have hinner : ∀ α : (ℝ → U) → (ℝ → W),
      sSup ((fun u ↦ G.dual.payoff t x (α u) u) '' G.dual.AdmW) =
      -sInf ((fun u ↦ G.payoff t x u (α u)) '' G.AdmU) := fun α ↦ by
    have hset : (fun u ↦ G.dual.payoff t x (α u) u) '' G.dual.AdmW =
        Neg.neg '' ((fun u ↦ G.payoff t x u (α u)) '' G.AdmU) := by
      rw [Set.image_image]; ext a; simp only [Set.mem_image]
      constructor <;> rintro ⟨u, hu, rfl⟩ <;> exact ⟨u, hu, by rw [hdual_pay]⟩
    rw [hset, hsSup_neg_img]
  unfold ekLowerVal ekUpperVal
  have hset : ((fun α ↦ sSup ((fun u ↦ G.dual.payoff t x (α u) u) '' G.dual.AdmW)) ''
        G.dual.NonantU) =
      Neg.neg '' ((fun α ↦ sInf ((fun u ↦ G.payoff t x u (α u)) '' G.AdmU)) '' G.NonantW) := by
    rw [Set.image_image]; ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, (hinner α).symm⟩
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, hinner α⟩
  rw [hset, hsInf_neg_img]

lemma ekUpperVal_abs_le {t : ℝ} (ht : 0 ≤ t) (x : H) :
    |G.ekUpperVal t x| ≤ G.M_L * t + G.M_g := by
  have := G.dual.ekLowerVal_abs_le ht x
  rw [G.dual_ekLowerVal_eq_neg ht x, abs_neg] at this
  exact this

lemma ekLowerVal_zero (x : H) : G.ekLowerVal 0 x = G.g x := by
  unfold ekLowerVal
  have heq : ∀ (β : (ℝ → W) → (ℝ → U)) (w : ℝ → W), G.payoff 0 x (β w) w = G.g x := fun β w ↦ by
    simp [payoff, G.runCost_zero, G.state_zero]
  have hset : ((fun β ↦ sSup ((fun w ↦ G.payoff 0 x (β w) w) '' G.AdmW)) '' G.NonantU) =
      {G.g x} := by
    ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨β, _, rfl⟩
      have h1 : (fun w ↦ G.payoff 0 x (β w) w) '' G.AdmW = {G.g x} := by
        ext a; simp only [Set.mem_image, Set.mem_singleton_iff, heq]
        exact ⟨fun ⟨_, _, ha⟩ ↦ ha.symm, fun ha ↦ by
          obtain ⟨w₀, hw₀⟩ := G.admW_nonempty; exact ⟨w₀, hw₀, ha.symm⟩⟩
      rw [h1, csSup_singleton]
    · rintro rfl
      obtain ⟨β₀, hβ₀⟩ := G.nonantU_nonempty
      refine ⟨β₀, hβ₀, ?_⟩
      have h1 : (fun w ↦ G.payoff 0 x (β₀ w) w) '' G.AdmW = {G.g x} := by
        ext a; simp only [Set.mem_image, Set.mem_singleton_iff, heq]
        exact ⟨fun ⟨_, _, ha⟩ ↦ ha.symm, fun ha ↦ by
          obtain ⟨w₀, hw₀⟩ := G.admW_nonempty; exact ⟨w₀, hw₀, ha.symm⟩⟩
      rw [h1, csSup_singleton]
  rw [hset, csInf_singleton]

lemma ekUpperVal_zero (x : H) : G.ekUpperVal 0 x = G.g x := by
  have h := G.dual_ekLowerVal_eq_neg le_rfl x
  rw [G.dual.ekLowerVal_zero] at h
  dsimp [dual] at h; linarith

/-- **Exact Evans–Souganidis (1984) Theorem 3.1 — Lower Value DPP over measurable controls!**
Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.1 (Lower value DPP)"]
theorem ekLowerVal_dpp_exact {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : H) :
    G.ekLowerVal t x =
      sInf ((fun β ↦ sSup ((fun w ↦
        G.runCost h x (β w) w + G.ekLowerVal (t - h) (G.state h x (β w) w)) '' G.AdmW))
        '' G.NonantU) := by
  have ht0 : 0 ≤ t := hh.trans ht
  have hth0 : 0 ≤ t - h := sub_nonneg.mpr ht
  set M := G.M_L * t + G.M_g
  set M₁ := G.M_L * (t - h) + G.M_g
  have hval_bd : ∀ y : H, |G.ekLowerVal (t - h) y| ≤ M₁ := fun y ↦ G.ekLowerVal_abs_le hth0 y
  have hshift_admW : ∀ {w : ℝ → W}, w ∈ G.AdmW → shiftCtrl h w ∈ G.AdmW :=
    fun hw ↦ ⟨hw.1.comp (measurable_id.add_const h), shiftCtrl_mem hw.2⟩
  have hshift_admU : ∀ {u : ℝ → U}, u ∈ G.AdmU → shiftCtrl h u ∈ G.AdmU :=
    fun hu ↦ ⟨hu.1.comp (measurable_id.add_const h), shiftCtrl_mem hu.2⟩
  have hsplice_admU : ∀ {u₁ u₂ : ℝ → U}, u₁ ∈ G.AdmU → u₂ ∈ G.AdmU → spliceCtrl h u₁ u₂ ∈ G.AdmU :=
    fun hu₁ hu₂ ↦ ⟨Measurable.ite measurableSet_Iio hu₁.1 (hu₂.1.comp (measurable_id.sub_const h)),
      spliceCtrl_mem hu₁.2 hu₂.2⟩
  have hsplice_admW : ∀ {w₁ w₂ : ℝ → W}, w₁ ∈ G.AdmW → w₂ ∈ G.AdmW → spliceCtrl h w₁ w₂ ∈ G.AdmW :=
    fun hw₁ hw₂ ↦ ⟨Measurable.ite measurableSet_Iio hw₁.1 (hw₂.1.comp (measurable_id.sub_const h)),
      spliceCtrl_mem hw₁.2 hw₂.2⟩
  apply le_antisymm
  · -- Direction `≤`: strategy splicing with `ε`-optimal continuations
    refine le_csInf (G.nonantU_nonempty.image _) ?_
    rintro _ ⟨β₁, hβ₁, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hex : ∀ y : H, ∃ β ∈ G.NonantU,
        sSup ((fun w ↦ G.payoff (t - h) y (β w) w) '' G.AdmW) ≤
          G.ekLowerVal (t - h) y + ε := fun y ↦ by
      have hlt : G.ekLowerVal (t - h) y < G.ekLowerVal (t - h) y + ε := by linarith
      obtain ⟨_, ⟨β, hβ, rfl⟩, hβ_lt⟩ := exists_lt_of_csInf_lt (G.nonantU_nonempty.image _) hlt
      exact ⟨β, hβ, hβ_lt.le⟩
    choose β₂ hβ₂_mem hβ₂_opt using hex
    let midState : (ℝ → W) → H := fun w ↦ G.state h x (β₁ w) w
    let βsp : (ℝ → W) → (ℝ → U) :=
      fun w ↦ spliceCtrl h (β₁ w) (β₂ (midState w) (shiftCtrl h w))
    have hβsp_mem : βsp ∈ G.NonantU := by
      refine ⟨fun s w₁ hw₁ w₂ hw₂ hagree r hr0 hr ↦ ?_,
        fun w hw ↦ hsplice_admU (hβ₁.2 w hw)
          ((hβ₂_mem (midState w)).2 (shiftCtrl h w) (hshift_admW hw))⟩
      dsimp [βsp, spliceCtrl]; split_ifs with hrh
      · exact hβ₁.1 s w₁ hw₁ w₂ hw₂ hagree r hr0 hr
      · have hagh : AgreeBefore h w₁ w₂ := fun q hq0 hq ↦
          hagree q hq0 (lt_of_lt_of_le hq (le_trans (le_of_not_gt hrh) hr.le))
        have hmh : midState w₁ = midState w₂ :=
          G.state_causal hh x (hβ₁.2 w₁ hw₁) (hβ₁.2 w₂ hw₂) hw₁ hw₂
            (hβ₁.1 h w₁ hw₁ w₂ hw₂ hagh) hagh
        rw [hmh]
        exact (hβ₂_mem (midState w₂)).1 (s - h) (shiftCtrl h w₁) (hshift_admW hw₁)
          (shiftCtrl h w₂) (hshift_admW hw₂)
          (fun q hq0 hq ↦ by dsimp [shiftCtrl]; exact hagree (q + h) (by linarith) (by linarith))
          (r - h) (by linarith) (by linarith)
    have hle_sp : G.ekLowerVal t x ≤
        sSup ((fun w ↦ G.payoff t x (βsp w) w) '' G.AdmW) :=
      csInf_le (G.bdd_lower_outer ht0 x) ⟨βsp, hβsp_mem, rfl⟩
    have hbdd_rhs : BddAbove ((fun w ↦
        G.runCost h x (β₁ w) w + G.ekLowerVal (t - h) (G.state h x (β₁ w) w)) '' G.AdmW) := by
      refine ⟨M + 2 * M₁, ?_⟩; rintro _ ⟨w, hw, rfl⟩
      have hpa := G.payoff_add hh ht x (hβ₁.2 w hw) hw
      have h1 := (le_abs_self _).trans (G.payoff_abs_le ht0 x (hβ₁.2 w hw) hw)
      have h2 := (abs_le.mp (G.payoff_abs_le hth0 (G.state h x (β₁ w) w)
        (hshift_admU (hβ₁.2 w hw)) (hshift_admW hw))).1
      have h3 := (abs_le.mp (hval_bd (G.state h x (β₁ w) w))).2
      linarith
    have hsup_le : sSup ((fun w ↦ G.payoff t x (βsp w) w) '' G.AdmW) ≤
        sSup ((fun w ↦
          G.runCost h x (β₁ w) w + G.ekLowerVal (t - h) (G.state h x (β₁ w) w)) '' G.AdmW) + ε := by
      refine csSup_le (G.admW_nonempty.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hagree_u : AgreeBefore h (βsp w) (β₁ w) := fun r _ hr ↦ by
        dsimp [βsp, spliceCtrl]; exact ite_eq_left hr
      have hst_eq : G.state h x (βsp w) w = G.state h x (β₁ w) w :=
        G.state_causal hh x (hβsp_mem.2 w hw) (hβ₁.2 w hw) hw hw hagree_u (fun _ _ _ ↦ rfl)
      have hrc_eq : G.runCost h x (βsp w) w = G.runCost h x (β₁ w) w :=
        G.runCost_causal hh x (hβsp_mem.2 w hw) (hβ₁.2 w hw) hw hw hagree_u (fun _ _ _ ↦ rfl)
      have hsh_ag : AgreeBefore (t - h) (shiftCtrl h (βsp w))
          (β₂ (midState w) (shiftCtrl h w)) := fun s hs0 _ ↦ by
        dsimp [shiftCtrl, βsp, spliceCtrl]
        rw [ite_eq_right (by linarith), show s + h - h = s by ring]
      have hpay_eq : G.payoff (t - h) (midState w) (shiftCtrl h (βsp w)) (shiftCtrl h w) =
          G.payoff (t - h) (midState w) (β₂ (midState w) (shiftCtrl h w)) (shiftCtrl h w) := by
        unfold payoff
        rw [G.runCost_causal hth0 _ (hshift_admU (hβsp_mem.2 w hw))
              ((hβ₂_mem (midState w)).2 (shiftCtrl h w) (hshift_admW hw))
              (hshift_admW hw) (hshift_admW hw) hsh_ag (fun _ _ _ ↦ rfl),
            G.state_causal hth0 _ (hshift_admU (hβsp_mem.2 w hw))
              ((hβ₂_mem (midState w)).2 (shiftCtrl h w) (hshift_admW hw))
              (hshift_admW hw) (hshift_admW hw) hsh_ag (fun _ _ _ ↦ rfl)]
      dsimp only
      rw [G.payoff_add hh ht x (hβsp_mem.2 w hw) hw, hrc_eq, hst_eq, hpay_eq]
      have hcont : G.payoff (t - h) (midState w) (β₂ (midState w) (shiftCtrl h w)) (shiftCtrl h w) ≤
          G.ekLowerVal (t - h) (midState w) + ε :=
        (le_csSup (G.bdd_payoff_W hth0 (midState w) (hβ₂_mem (midState w)))
          ⟨shiftCtrl h w, hshift_admW hw, rfl⟩).trans (hβ₂_opt (midState w))
      have hterm := le_csSup hbdd_rhs ⟨w, hw, rfl⟩
      dsimp [midState] at hcont ⊢; linarith
    exact hle_sp.trans hsup_le
  · -- Direction `≥`: freezing prefix control `w₁` on `[0, h)`
    refine le_csInf (G.nonantU_nonempty.image _) ?_
    rintro _ ⟨β, hβ, rfl⟩
    have hbdd_out : BddBelow ((fun β' ↦ sSup ((fun w ↦
        G.runCost h x (β' w) w + G.ekLowerVal (t - h) (G.state h x (β' w) w)) '' G.AdmW))
        '' G.NonantU) := by
      obtain ⟨w₀, hw₀⟩ := G.admW_nonempty
      refine ⟨-(M + 2 * M₁), ?_⟩; rintro _ ⟨β', hβ', rfl⟩
      have hbdd_in : BddAbove ((fun w ↦
          G.runCost h x (β' w) w + G.ekLowerVal (t - h) (G.state h x (β' w) w)) '' G.AdmW) := by
        refine ⟨M + 2 * M₁, ?_⟩; rintro _ ⟨w, hw, rfl⟩
        have hpa := G.payoff_add hh ht x (hβ'.2 w hw) hw
        have h1 := (le_abs_self _).trans (G.payoff_abs_le ht0 x (hβ'.2 w hw) hw)
        have h2 := (abs_le.mp (G.payoff_abs_le hth0 (G.state h x (β' w) w)
          (hshift_admU (hβ'.2 w hw)) (hshift_admW hw))).1
        have h3 := (abs_le.mp (hval_bd (G.state h x (β' w) w))).2
        linarith
      have hlo : -(M + 2 * M₁) ≤
          G.runCost h x (β' w₀) w₀ + G.ekLowerVal (t - h) (G.state h x (β' w₀) w₀) := by
        have hpa := G.payoff_add hh ht x (hβ'.2 w₀ hw₀) hw₀
        have h1 := (abs_le.mp (G.payoff_abs_le ht0 x (hβ'.2 w₀ hw₀) hw₀)).1
        have h2 := (abs_le.mp (G.payoff_abs_le hth0 (G.state h x (β' w₀) w₀)
          (hshift_admU (hβ'.2 w₀ hw₀)) (hshift_admW hw₀))).2
        have h3 := (abs_le.mp (hval_bd (G.state h x (β' w₀) w₀))).1
        linarith
      exact hlo.trans (le_csSup hbdd_in ⟨w₀, hw₀, rfl⟩)
    refine (csInf_le hbdd_out ⟨β, hβ, rfl⟩).trans ?_
    refine csSup_le (G.admW_nonempty.image _) ?_
    rintro _ ⟨w₁, hw₁, rfl⟩
    let βtilde : (ℝ → W) → (ℝ → U) := fun w₂ ↦ shiftCtrl h (β (spliceCtrl h w₁ w₂))
    have hβtilde_mem : βtilde ∈ G.NonantU := by
      refine ⟨fun s w₂ hw₂ w₂' hw₂' hagree r hr0 hr ↦ ?_,
        fun w₂ hw₂ ↦ hshift_admU (hβ.2 _ (hsplice_admW hw₁ hw₂))⟩
      dsimp [βtilde, shiftCtrl]
      refine hβ.1 (s + h) (spliceCtrl h w₁ w₂) (hsplice_admW hw₁ hw₂)
        (spliceCtrl h w₁ w₂') (hsplice_admW hw₁ hw₂') ?_ (r + h) (by linarith) (by linarith)
      refine agreeBefore_spliceCtrl_of_agree (fun _ _ _ ↦ rfl) fun q _ hq1 hq2 ↦ ?_
      exact hagree (q - h) (by linarith) (by linarith)
    set y : H := G.state h x (β w₁) w₁
    have hlow : G.ekLowerVal (t - h) y ≤
        sSup ((fun w₂ ↦ G.payoff (t - h) y (βtilde w₂) w₂) '' G.AdmW) :=
      csInf_le (G.bdd_lower_outer hth0 y) ⟨βtilde, hβtilde_mem, rfl⟩
    have hsub : sSup ((fun w₂ ↦ G.payoff (t - h) y (βtilde w₂) w₂) '' G.AdmW) ≤
        sSup ((fun w ↦ G.payoff t x (β w) w) '' G.AdmW) - G.runCost h x (β w₁) w₁ := by
      refine csSup_le (G.admW_nonempty.image _) ?_
      rintro _ ⟨w₂, hw₂, rfl⟩
      let w := spliceCtrl h w₁ w₂
      have hw_mem : w ∈ G.AdmW := hsplice_admW hw₁ hw₂
      have hagree_w : AgreeBefore h w w₁ := fun r _ hr ↦ by
        dsimp [w, spliceCtrl]; exact ite_eq_left hr
      have hagree_u : AgreeBefore h (β w) (β w₁) := hβ.1 h w hw_mem w₁ hw₁ hagree_w
      have hrc_eq : G.runCost h x (β w) w = G.runCost h x (β w₁) w₁ :=
        G.runCost_causal hh x (hβ.2 w hw_mem) (hβ.2 w₁ hw₁) hw_mem hw₁ hagree_u hagree_w
      have hst_eq : G.state h x (β w) w = y :=
        G.state_causal hh x (hβ.2 w hw_mem) (hβ.2 w₁ hw₁) hw_mem hw₁ hagree_u hagree_w
      have hsh_ag : AgreeBefore (t - h) (shiftCtrl h w) w₂ := fun s hs0 _ ↦ by
        dsimp [shiftCtrl, w, spliceCtrl]
        rw [ite_eq_right (by linarith), show s + h - h = s by ring]
      have hpay_eq : G.payoff (t - h) y (shiftCtrl h (β w)) (shiftCtrl h w) =
          G.payoff (t - h) y (βtilde w₂) w₂ := by
        unfold payoff
        rw [G.runCost_causal hth0 y (hshift_admU (hβ.2 w hw_mem)) (hβtilde_mem.2 w₂ hw₂)
              (hshift_admW hw_mem) hw₂ (fun _ _ _ ↦ rfl) hsh_ag,
            G.state_causal hth0 y (hshift_admU (hβ.2 w hw_mem)) (hβtilde_mem.2 w₂ hw₂)
              (hshift_admW hw_mem) hw₂ (fun _ _ _ ↦ rfl) hsh_ag]
      have hpay : G.runCost h x (β w₁) w₁ + G.payoff (t - h) y (βtilde w₂) w₂ =
          G.payoff t x (β w) w := by
        rw [G.payoff_add hh ht x (hβ.2 w hw_mem) hw_mem, hrc_eq, hst_eq, hpay_eq]
      have hle := le_csSup (G.bdd_payoff_W ht0 x hβ) ⟨w, hw_mem, rfl⟩
      linarith
    linarith

/-- **Spatial Lipschitz continuity of `ekLowerVal`** via Grönwall (uniform on `[0, T]`). -/
lemma ekLowerVal_lipschitz_x {t : ℝ} (ht : 0 ≤ t) (x y : H) :
    |G.ekLowerVal t x - G.ekLowerVal t y| ≤
      (G.L_L * t + G.L_g) * Real.exp (G.L_f * t) * ‖x - y‖ := by
  have hle : ∀ a b : H, G.ekLowerVal t a - G.ekLowerVal t b ≤
      (G.L_L * t + G.L_g) * Real.exp (G.L_f * t) * ‖a - b‖ := fun a b ↦ by
    suffices G.ekLowerVal t a ≤ G.ekLowerVal t b +
        (G.L_L * t + G.L_g) * Real.exp (G.L_f * t) * ‖a - b‖ by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨β, hβ, rfl⟩, hβ_lt⟩ := exists_lt_of_csInf_lt (G.nonantU_nonempty.image _)
      (show G.ekLowerVal t b < G.ekLowerVal t b + ε by linarith)
    have h1 : G.ekLowerVal t a ≤ sSup ((fun w ↦ G.payoff t a (β w) w) '' G.AdmW) :=
      csInf_le (G.bdd_lower_outer ht a) ⟨β, hβ, rfl⟩
    have h2 : sSup ((fun w ↦ G.payoff t a (β w) w) '' G.AdmW) ≤
        sSup ((fun w ↦ G.payoff t b (β w) w) '' G.AdmW) +
        (G.L_L * t + G.L_g) * Real.exp (G.L_f * t) * ‖a - b‖ := by
      refine csSup_le (G.admW_nonempty.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hd := (abs_le.mp (G.payoff_sub_abs_le ht a b (hβ.2 w hw) hw)).2
      have hs := le_csSup (G.bdd_payoff_W ht b hβ) ⟨w, hw, rfl⟩
      linarith
    linarith
  refine abs_le.mpr ⟨?_, hle x y⟩
  have := hle y x; rw [norm_sub_rev] at this; linarith

lemma ekUpperVal_lipschitz_x {t : ℝ} (ht : 0 ≤ t) (x y : H) :
    |G.ekUpperVal t x - G.ekUpperVal t y| ≤
      (G.L_L * t + G.L_g) * Real.exp (G.L_f * t) * ‖x - y‖ := by
  have := G.dual.ekLowerVal_lipschitz_x ht x y
  rw [G.dual_ekLowerVal_eq_neg ht x, G.dual_ekLowerVal_eq_neg ht y] at this
  rw [show -G.ekUpperVal t x - -G.ekUpperVal t y = -(G.ekUpperVal t x - G.ekUpperVal t y) by ring,
    abs_neg] at this
  exact this

/-- **Time Lipschitz continuity of `ekLowerVal`** on `[0, T]`, deduced directly from the exact
DPP + uniform trajectory displacement `‖y(h) - x‖ ≤ M_f * h` + spatial Lipschitz continuity! -/
lemma ekLowerVal_lipschitz_t {T t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x : H) :
    |G.ekLowerVal t₁ x - G.ekLowerVal t₂ x| ≤
      (G.M_L + (G.L_L * T + G.L_g) * Real.exp (G.L_f * T) * G.M_f) * |t₁ - t₂| := by
  set C := G.M_L + (G.L_L * T + G.L_g) * Real.exp (G.L_f * T) * G.M_f
  have hle : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → |G.ekLowerVal t x - G.ekLowerVal s x| ≤
      C * (t - s) := fun {s t} hs0 hst htT ↦ by
    set h := t - s
    have hh : 0 ≤ h := sub_nonneg.mpr hst
    have ht0 : 0 ≤ t := hs0.trans hst
    have hdpp := G.ekLowerVal_dpp_exact hh (by linarith : h ≤ t) x
    rw [show t - h = s by ring] at hdpp
    have hstep : ∀ (β : (ℝ → W) → (ℝ → U)) (hβ : β ∈ G.NonantU) (w : ℝ → W) (hw : w ∈ G.AdmW),
        |(G.runCost h x (β w) w + G.ekLowerVal s (G.state h x (β w) w)) - G.ekLowerVal s x| ≤
          C * h := fun β hβ w hw ↦ by
      have hrc : |G.runCost h x (β w) w| ≤ G.M_L * h := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := G.M_L)
          (a := (0 : ℝ)) (b := h) (f := fun r ↦ G.L (G.traj x (β w) w r) (β w r) (w r))
          fun r _ ↦ by rw [Real.norm_eq_abs]; exact G.hL_bd _ _ ((hβ.2 w hw).2 r) _ (hw.2 r)
        simpa [runCost, Real.norm_eq_abs, abs_of_nonneg hh] using hbd
      have hlip : |G.ekLowerVal s (G.state h x (β w) w) - G.ekLowerVal s x| ≤
          (G.L_L * T + G.L_g) * Real.exp (G.L_f * T) * G.M_f * h := by
        calc |G.ekLowerVal s (G.state h x (β w) w) - G.ekLowerVal s x|
            ≤ (G.L_L * s + G.L_g) * Real.exp (G.L_f * s) * ‖G.state h x (β w) w - x‖ :=
              G.ekLowerVal_lipschitz_x hs0 _ _
          _ ≤ (G.L_L * T + G.L_g) * Real.exp (G.L_f * T) * (G.M_f * h) := by
              have hT0 : 0 ≤ T := (hs0.trans hst).trans htT
              have hcoef : 0 ≤ G.L_L * T + G.L_g :=
                add_nonneg (mul_nonneg G.hLL hT0) G.hLg
              refine mul_le_mul ?_ (G.traj_disp_le ⟨hh, le_rfl⟩ x (hβ.2 w hw) hw)
                (norm_nonneg _) (mul_nonneg hcoef (Real.exp_nonneg _))
              refine mul_le_mul
                (add_le_add (mul_le_mul_of_nonneg_left (hst.trans htT) G.hLL) le_rfl)
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hst.trans htT) G.hLf))
                (Real.exp_nonneg _) hcoef
          _ = (G.L_L * T + G.L_g) * Real.exp (G.L_f * T) * G.M_f * h := by ring
      calc |(G.runCost h x (β w) w + G.ekLowerVal s (G.state h x (β w) w)) - G.ekLowerVal s x|
          = |G.runCost h x (β w) w + (G.ekLowerVal s (G.state h x (β w) w) - G.ekLowerVal s x)| :=
            by ring_nf
        _ ≤ |G.runCost h x (β w) w| + |G.ekLowerVal s (G.state h x (β w) w) - G.ekLowerVal s x| :=
            abs_add_le _ _
        _ ≤ C * h := by dsimp [C]; linarith
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [hdpp]
      have hge : G.ekLowerVal s x - C * h ≤
          sInf ((fun β ↦ sSup ((fun w ↦
            G.runCost h x (β w) w + G.ekLowerVal s (G.state h x (β w) w)) '' G.AdmW))
            '' G.NonantU) := by
        refine le_csInf (G.nonantU_nonempty.image _) ?_
        rintro _ ⟨β, hβ, rfl⟩
        obtain ⟨w₀, hw₀⟩ := G.admW_nonempty
        have hlo : G.ekLowerVal s x - C * h ≤
            G.runCost h x (β w₀) w₀ + G.ekLowerVal s (G.state h x (β w₀) w₀) := by
          linarith [(abs_le.mp (hstep β hβ w₀ hw₀)).1]
        have hbd_in : BddAbove ((fun w ↦
            G.runCost h x (β w) w + G.ekLowerVal s (G.state h x (β w) w)) '' G.AdmW) :=
          ⟨G.ekLowerVal s x + C * h, by
            rintro _ ⟨w, hw, rfl⟩; linarith [(abs_le.mp (hstep β hβ w hw)).2]⟩
        exact hlo.trans (le_csSup hbd_in ⟨w₀, hw₀, rfl⟩)
      linarith
    · rw [hdpp]
      obtain ⟨β₀, hβ₀⟩ := G.nonantU_nonempty
      have hbd_out : BddBelow ((fun β ↦ sSup ((fun w ↦
          G.runCost h x (β w) w + G.ekLowerVal s (G.state h x (β w) w)) '' G.AdmW))
          '' G.NonantU) :=
        ⟨G.ekLowerVal s x - C * h, by
          rintro _ ⟨β, hβ, rfl⟩
          obtain ⟨w₀, hw₀⟩ := G.admW_nonempty
          have hbd_in : BddAbove ((fun w ↦
              G.runCost h x (β w) w + G.ekLowerVal s (G.state h x (β w) w)) '' G.AdmW) :=
            ⟨G.ekLowerVal s x + C * h, by
              rintro _ ⟨w, hw, rfl⟩; linarith [(abs_le.mp (hstep β hβ w hw)).2]⟩
          exact (by linarith [(abs_le.mp (hstep β hβ w₀ hw₀)).1] :
            G.ekLowerVal s x - C * h ≤ _).trans (le_csSup hbd_in ⟨w₀, hw₀, rfl⟩)⟩
      have hhi : sInf ((fun β ↦ sSup ((fun w ↦
          G.runCost h x (β w) w + G.ekLowerVal s (G.state h x (β w) w)) '' G.AdmW))
          '' G.NonantU) ≤ G.ekLowerVal s x + C * h :=
        (csInf_le hbd_out ⟨β₀, hβ₀, rfl⟩).trans
          (csSup_le (G.admW_nonempty.image _) fun _ ⟨w, hw, he⟩ ↦ by
            rw [← he]; linarith [(abs_le.mp (hstep β₀ hβ₀ w hw)).2])
      linarith
  by_cases h12 : t₁ ≤ t₂
  · rw [abs_sub_comm (G.ekLowerVal t₁ x), abs_sub_comm t₁ t₂,
      abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hle ht₁.1 h12 ht₂.2
  · have h21 : t₂ ≤ t₁ := le_of_not_ge h12
    rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hle ht₂.1 h21 ht₁.2

lemma ekUpperVal_lipschitz_t {T t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x : H) :
    |G.ekUpperVal t₁ x - G.ekUpperVal t₂ x| ≤
      (G.M_L + (G.L_L * T + G.L_g) * Real.exp (G.L_f * T) * G.M_f) * |t₁ - t₂| := by
  have := G.dual.ekLowerVal_lipschitz_t ht₁ ht₂ x
  rw [G.dual_ekLowerVal_eq_neg ht₁.1 x, G.dual_ekLowerVal_eq_neg ht₂.1 x] at this
  rw [show -G.ekUpperVal t₁ x - -G.ekUpperVal t₂ x = -(G.ekUpperVal t₁ x - G.ekUpperVal t₂ x)
    by ring, abs_neg] at this
  exact this

/-- **Joint continuity of `ekLowerVal` on `[0, T] × H`**. -/
lemma ekLowerVal_continuousOn {T : ℝ} :
    ContinuousOn (Function.uncurry G.ekLowerVal) (Icc 0 T ×ˢ univ) := by
  set Kx := (G.L_L * T + G.L_g) * Real.exp (G.L_f * T)
  set Kt := G.M_L + Kx * G.M_f
  by_cases hT : 0 ≤ T
  · have hKx' : 0 ≤ Kx := by have := G.hLL; have := G.hLg; positivity
    have hKt' : 0 ≤ Kt := by have := G.hML; have := G.hMf; positivity
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Kt + Kx, by linarith⟩) ?_).continuousOn
    intro p hp q hq
    rw [Real.dist_eq, Function.uncurry, Function.uncurry]
    have htp : p.1 ∈ Icc 0 T := hp.1
    have htq : q.1 ∈ Icc 0 T := hq.1
    have h1 := G.ekLowerVal_lipschitz_t htp htq p.2
    have h2 : |G.ekLowerVal q.1 p.2 - G.ekLowerVal q.1 q.2| ≤ Kx * ‖p.2 - q.2‖ := by
      refine (G.ekLowerVal_lipschitz_x htq.1 p.2 q.2).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left htq.2 G.hLL) le_rfl)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htq.2 G.hLf))
        (Real.exp_nonneg _) (by have := G.hLL; have := G.hLg; nlinarith [htq.1, htq.2])
    have hdt : |p.1 - q.1| ≤ dist p q := le_max_left _ _
    have hdx : ‖p.2 - q.2‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_right _ _
    calc |G.ekLowerVal p.1 p.2 - G.ekLowerVal q.1 q.2|
        = |(G.ekLowerVal p.1 p.2 - G.ekLowerVal q.1 p.2) +
           (G.ekLowerVal q.1 p.2 - G.ekLowerVal q.1 q.2)| := by ring_nf
      _ ≤ |G.ekLowerVal p.1 p.2 - G.ekLowerVal q.1 p.2| +
          |G.ekLowerVal q.1 p.2 - G.ekLowerVal q.1 q.2| := abs_add_le _ _
      _ ≤ Kt * |p.1 - q.1| + Kx * ‖p.2 - q.2‖ := add_le_add h1 h2
      _ ≤ Kt * dist p q + Kx * dist p q :=
          add_le_add (mul_le_mul_of_nonneg_left hdt hKt') (mul_le_mul_of_nonneg_left hdx hKx')
      _ = (Kt + Kx) * dist p q := by ring
  · have : Icc (0 : ℝ) T ×ˢ (univ : Set H) = ∅ := by
      ext ⟨t, _⟩
      simp only [mem_prod, mem_Icc, mem_univ, and_true, mem_empty_iff_false, iff_false, not_and,
        not_le]
      intro ht0; linarith
    rw [this]; exact continuousOn_empty _

/-- **Joint continuity of `ekUpperVal` on `[0, T] × H`**. -/
lemma ekUpperVal_continuousOn {T : ℝ} :
    ContinuousOn (Function.uncurry G.ekUpperVal) (Icc 0 T ×ˢ univ) := by
  have hc := G.dual.ekLowerVal_continuousOn (T := T)
  refine hc.neg.congr ?_
  intro p hp
  dsimp [Function.uncurry]
  rw [G.dual_ekLowerVal_eq_neg hp.1.1 p.2, neg_neg]

/-- **Backward-ray FTC along any Carathéodory trajectory** for a `C¹` viscosity test function `φ`:
`∫₀ʰ (φₜ(t₀ - s, y(s)) + ⟪φₓ(t₀ - s, y(s)), f(y(s), u(s), w(s))⟫) ds = φ(t₀, x₀) - φ(t₀ - h, y(h))`.
Proved unconditionally via local Lipschitzness of `φ` on a ball around `(t₀, x₀)` and
`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`. -/
private lemma testFun_backward_ftc
    {φ φt : ℝ → H → ℝ} {φx : ℝ → H → H} {t₀ : ℝ} {x₀ : H}
    (hφt : ∀ t' x', HasDerivAt (fun s ↦ φ s x') (φt t' x') t')
    (hφx : ∀ t' x', HasFDerivAt (φ t') ((innerSL ℝ) (φx t' x')) x')
    (hφtc : Continuous (Function.uncurry φt))
    (hφxc : Continuous (Function.uncurry φx))
    {ρ : ℝ} (_hρ : 0 < ρ) {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hbd : ∀ q ∈ Metric.closedBall (t₀, x₀) ρ, |φt q.1 q.2| + ‖φx q.1 q.2‖ ≤ Mφ)
    {h : ℝ} (hh : 0 ≤ h) (hhρ : max 1 G.M_f * h ≤ ρ)
    {u : ℝ → U} {w : ℝ → W} (hu : u ∈ G.AdmU) (hw : w ∈ G.AdmW) :
    let y := G.traj x₀ u w
    IntervalIntegrable (fun s ↦ φt (t₀ - s) (y s) + ⟪φx (t₀ - s) (y s), G.f (y s) (u s) (w s)⟫_ℝ)
      volume 0 h ∧
    (∫ s in (0 : ℝ)..h, (φt (t₀ - s) (y s) + ⟪φx (t₀ - s) (y s), G.f (y s) (u s) (w s)⟫_ℝ)) =
      φ t₀ x₀ - φ (t₀ - h) (y h) := by
  intro y
  have hmem_ball : ∀ s ∈ Icc 0 h, (t₀ - s, y s) ∈ Metric.closedBall (t₀, x₀) ρ := fun s hs ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [Real.dist_eq, show t₀ - s - t₀ = -s by ring, abs_neg, abs_of_nonneg hs.1]
      exact (hs.2.trans (le_trans (by nlinarith [le_max_left (1 : ℝ) G.M_f]) hhρ))
    · rw [dist_eq_norm]
      calc ‖y s - x₀‖ ≤ G.M_f * s := G.traj_disp_le hs x₀ hu hw
        _ ≤ G.M_f * h := mul_le_mul_of_nonneg_left hs.2 G.hMf
        _ ≤ max 1 G.M_f * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh
        _ ≤ ρ := hhρ
  have hφ_lip : LipschitzOnWith ⟨Mφ, hMφ⟩ (Function.uncurry φ) (Metric.closedBall (t₀, x₀) ρ) := by
    refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun q ↦ φt q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ H +
        (innerSL ℝ (φx q.1 q.2)).comp (ContinuousLinearMap.snd ℝ ℝ H))
      (fun q _ ↦ ((testFun_hasStrictFDerivAt hφt hφx hφtc hφxc q).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
            mul_comm])).hasFDerivWithinAt)
      (fun q hq ↦ ?_)
      (convex_closedBall (t₀, x₀) ρ)
    change ‖φt q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ H +
      (innerSL ℝ (φx q.1 q.2)).comp (ContinuousLinearMap.snd ℝ ℝ H)‖ ≤ Mφ
    refine ContinuousLinearMap.opNorm_le_bound _ hMφ fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', add_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
    have h1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
    have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    calc |φt q.1 q.2 * v.1 + ⟪φx q.1 q.2, v.2⟫_ℝ|
        ≤ |φt q.1 q.2 * v.1| + |⟪φx q.1 q.2, v.2⟫_ℝ| := abs_add_le _ _
      _ ≤ |φt q.1 q.2| * |v.1| + ‖φx q.1 q.2‖ * ‖v.2‖ := by
          rw [abs_mul]; exact add_le_add le_rfl (abs_real_inner_le_norm _ _)
      _ ≤ |φt q.1 q.2| * ‖v‖ + ‖φx q.1 q.2‖ * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (|φt q.1 q.2| + ‖φx q.1 q.2‖) * ‖v‖ := by ring
      _ ≤ Mφ * ‖v‖ := mul_le_mul_of_nonneg_right (hbd q hq) (norm_nonneg _)
  let γ : ℝ → ℝ × H := fun s ↦ (t₀ - s, y s)
  let gfun : ℝ → ℝ := fun s ↦ φ (t₀ - s) (y s)
  have hg_ac : AbsolutelyContinuousOnInterval gfun 0 h := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Mφ * max 1 G.M_f, mul_nonneg hMφ (by positivity)⟩)
      fun s₁ hs₁ s₂ hs₂ ↦ ?_).absolutelyContinuousOnInterval
    rw [uIcc_of_le hh] at hs₁ hs₂
    have h1 := hφ_lip.dist_le_mul (γ s₁) (hmem_ball s₁ hs₁) (γ s₂) (hmem_ball s₂ hs₂)
    have hγd : dist (γ s₁) (γ s₂) ≤ max 1 G.M_f * dist s₁ s₂ := by
      rw [Prod.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · rw [Real.dist_eq, show t₀ - s₁ - (t₀ - s₂) = -(s₁ - s₂) by ring, abs_neg]
        simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) G.M_f) (abs_nonneg (s₁ - s₂))
      · rw [dist_eq_norm]
        exact (G.traj_lipschitz_t hs₁ hs₂ x₀ hu hw).trans
          (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) G.M_f) (abs_nonneg (s₁ - s₂)))
    calc dist (gfun s₁) (gfun s₂)
        ≤ Mφ * dist (γ s₁) (γ s₂) := h1
      _ ≤ Mφ * (max 1 G.M_f * dist s₁ s₂) := mul_le_mul_of_nonneg_left hγd hMφ
      _ = Mφ * max 1 G.M_f * dist s₁ s₂ := by ring
  let d : ℝ → ℝ := fun s ↦ φt (t₀ - s) (y s) + ⟪φx (t₀ - s) (y s), G.f (y s) (u s) (w s)⟫_ℝ
  have hder : ∀ᵐ s ∂volume.restrict (Icc 0 h), HasDerivAt gfun (-d s) s := by
    filter_upwards [G.traj_ae_hasDerivAt hh x₀ hu hw] with s hys
    have hWf := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t₀ - s, y s)).hasFDerivAt
    have hpair : HasDerivAt γ ((-1 : ℝ), -G.f (y s) (u s) (w s)) s :=
      ((hasDerivAt_const s t₀).sub (hasDerivAt_id s) |>.congr_deriv (by ring)).prodMk hys
    refine (hWf.comp_hasDerivAt s hpair).congr_deriv ?_
    simp [d, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, inner_neg_right, smul_eq_mul]
    ring
  have hae_eq : ∀ᵐ s ∂volume, s ∈ uIoc 0 h → deriv gfun s = -d s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hder] with s hs hsm
    rw [uIoc_of_le hh] at hsm
    exact (hs ⟨hsm.1.le, hsm.2⟩).deriv
  have hint_neg : IntervalIntegrable (fun s ↦ -d s) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hh]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp
      (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hg_ac)).congr_fun_ae
      (hder.mono fun s hs ↦ hs.deriv)
  have hftc : (∫ s in (0 : ℝ)..h, d s) = φ t₀ x₀ - φ (t₀ - h) (y h) := by
    have hcongr : (∫ s in (0 : ℝ)..h, deriv gfun s) = ∫ s in (0 : ℝ)..h, -d s :=
      intervalIntegral.integral_congr_ae hae_eq
    have hsub := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hg_ac
    rw [hcongr, intervalIntegral.integral_neg] at hsub
    have hg0 : gfun 0 = φ t₀ x₀ := by
      simp [gfun, y, show G.traj x₀ u w 0 = x₀ from G.state_zero x₀ u w]
    change -(∫ s in (0 : ℝ)..h, d s) = gfun h - gfun 0 at hsub
    rw [hg0] at hsub
    dsimp [gfun] at hsub
    linarith
  exact ⟨by convert hint_neg.neg using 1; funext s; simp [d], hftc⟩

/-- **Unconditional Evans–Souganidis (1984) Theorem 3.2 — Lower Value Viscosity Solution!**
On an arbitrary real Hilbert space `H` with state-dependent bounded Lipschitz dynamics `(f, L)`
and terminal payoff `g`, `G.ekLowerVal` is unconditionally a multidimensional viscosity solution
of `∂ₜV⁻ + H⁻(x, DV⁻) = 0` on `[0, T] × H`. **ZERO `hdpp`, ZERO `hsub`, ZERO `hsup`!**
Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2 (Unconditional lower Isaacs solution)"]
theorem ekLowerVal_isLocalSolutionOn (T : ℝ) :
    IsLocalSolutionOn (fun x _ p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekLowerVal := by
  have hba : ∀ x p : H, ∀ w ∈ G.wSet,
      BddAbove ((fun u ↦ isaacsKernel G.f G.L x p u w) '' G.uSet) := fun x p w hw ↦
    ⟨‖p‖ * G.M_f + G.M_L, by
      rintro _ ⟨u, hu, rfl⟩
      dsimp [isaacsKernel]
      have h1 := (real_inner_le_norm p (G.f x u w)).trans
        (mul_le_mul_of_nonneg_left (G.hf_bd x u hu w hw) (norm_nonneg p))
      have h2 := (abs_le.mp (G.hL_bd x u hu w hw)).1
      linarith⟩
  have hbb_out : ∀ x p : H,
      BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel G.f G.L x p u w) '' G.uSet)) '' G.wSet) :=
    fun x p ↦ by
      obtain ⟨u₀, hu₀⟩ := G.uSet_ne
      refine ⟨-(‖p‖ * G.M_f + G.M_L), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have h1 := (abs_le.mp (abs_real_inner_le_norm p (G.f x u₀ w) |> fun hi ↦
        hi.trans (mul_le_mul_of_nonneg_left (G.hf_bd x u₀ hu₀ w hw) (norm_nonneg p)))).1
      have h2 := (abs_le.mp (G.hL_bd x u₀ hu₀ w hw)).2
      exact (by dsimp [isaacsKernel]; linarith :
        -(‖p‖ * G.M_f + G.M_L) ≤ isaacsKernel G.f G.L x p u₀ w).trans
        (le_csSup (hba x p w hw) ⟨u₀, hu₀, rfl⟩)
  -- Uniform local approximation of `φₜ(t₀-s, y(s)) + K(y(s), φₓ(t₀-s, y(s)), u, w)`:
  have happrox : ∀ (φt : ℝ → H → ℝ) (φx : ℝ → H → H) (t₀ : ℝ) (x₀ : H),
      Continuous (Function.uncurry φt) → Continuous (Function.uncurry φx) →
      ∀ ε > 0, ∃ ρ > 0, ∃ Mφ ≥ 0,
        (∀ q ∈ Metric.closedBall (t₀, x₀) ρ, |φt q.1 q.2| + ‖φx q.1 q.2‖ ≤ Mφ) ∧
        (∀ q ∈ Metric.closedBall (t₀, x₀) ρ, ∀ u ∈ G.uSet, ∀ w ∈ G.wSet,
          |(φt q.1 q.2 + isaacsKernel G.f G.L q.2 (φx q.1 q.2) u w) -
           (φt t₀ x₀ + isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w)| ≤ ε) := by
    intro φt φx t₀ x₀ hφtc hφxc ε hε
    let K0 : ℝ := 1 + G.M_f + ‖φx t₀ x₀‖ * G.L_f + G.L_L
    have hK0_pos : 0 < K0 := by have := G.hMf; have := G.hLf; have := G.hLL; positivity
    set δ : ℝ := ε / K0
    have hδ_pos : 0 < δ := div_pos hε hK0_pos
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ :=
      Metric.continuousAt_iff.mp (hφtc.continuousAt (x := (t₀, x₀))) δ hδ_pos
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ :=
      Metric.continuousAt_iff.mp (hφxc.continuousAt (x := (t₀, x₀))) δ hδ_pos
    set ρ : ℝ := min (min (ρ₁ / 2) (ρ₂ / 2)) δ
    have hρ_pos : 0 < ρ := lt_min (lt_min (half_pos hρ₁_pos) (half_pos hρ₂_pos)) hδ_pos
    set Mφ : ℝ := |φt t₀ x₀| + ‖φx t₀ x₀‖ + 2 * δ
    refine ⟨ρ, hρ_pos, Mφ, by positivity, ?_, ?_⟩
    · intro q hq
      have h1 : dist q (t₀, x₀) < ρ₁ :=
        (Metric.mem_closedBall.mp hq).trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans
          (min_le_left _ _)) (half_lt_self hρ₁_pos))
      have h2 : dist q (t₀, x₀) < ρ₂ :=
        (Metric.mem_closedBall.mp hq).trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans
          (min_le_right _ _)) (half_lt_self hρ₂_pos))
      have hdt : |φt q.1 q.2 - φt t₀ x₀| < δ := by
        simpa [Real.dist_eq, Function.uncurry] using hρ₁ h1
      have hdx : ‖φx q.1 q.2 - φx t₀ x₀‖ < δ := by
        simpa [dist_eq_norm, Function.uncurry] using hρ₂ h2
      have hta : |φt q.1 q.2| ≤ |φt t₀ x₀| + δ := by
        have := abs_sub_abs_le_abs_sub (φt q.1 q.2) (φt t₀ x₀); linarith
      have hxa : ‖φx q.1 q.2‖ ≤ ‖φx t₀ x₀‖ + δ := by
        have := norm_sub_norm_le (φx q.1 q.2) (φx t₀ x₀); linarith
      dsimp [Mφ]; linarith
    · intro q hq u hu w hw
      have h1 : dist q (t₀, x₀) < ρ₁ :=
        (Metric.mem_closedBall.mp hq).trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans
          (min_le_left _ _)) (half_lt_self hρ₁_pos))
      have h2 : dist q (t₀, x₀) < ρ₂ :=
        (Metric.mem_closedBall.mp hq).trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans
          (min_le_right _ _)) (half_lt_self hρ₂_pos))
      have hdt : |φt q.1 q.2 - φt t₀ x₀| ≤ δ :=
        (by simpa [Real.dist_eq, Function.uncurry] using hρ₁ h1 : _ < δ).le
      have hdx : ‖φx q.1 q.2 - φx t₀ x₀‖ ≤ δ :=
        (by simpa [dist_eq_norm, Function.uncurry] using hρ₂ h2 : _ < δ).le
      have hy : ‖q.2 - x₀‖ ≤ δ := by
        calc ‖q.2 - x₀‖ = dist q.2 x₀ := (dist_eq_norm _ _).symm
          _ ≤ dist q (t₀, x₀) := le_max_right _ _
          _ ≤ ρ := Metric.mem_closedBall.mp hq
          _ ≤ δ := min_le_right _ _
      have hi1 : |⟪φx q.1 q.2 - φx t₀ x₀, G.f q.2 u w⟫_ℝ| ≤ δ * G.M_f :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hdx (G.hf_bd q.2 u hu w hw) (norm_nonneg _)
          hδ_pos.le)
      have hi2 : |⟪φx t₀ x₀, G.f q.2 u w - G.f x₀ u w⟫_ℝ| ≤ ‖φx t₀ x₀‖ * G.L_f * δ := by
        calc |⟪φx t₀ x₀, G.f q.2 u w - G.f x₀ u w⟫_ℝ|
            ≤ ‖φx t₀ x₀‖ * ‖G.f q.2 u w - G.f x₀ u w‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖φx t₀ x₀‖ * (G.L_f * ‖q.2 - x₀‖) :=
              mul_le_mul_of_nonneg_left (G.hf_lip q.2 x₀ u hu w hw) (norm_nonneg _)
          _ ≤ ‖φx t₀ x₀‖ * (G.L_f * δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy G.hLf) (norm_nonneg _)
          _ = ‖φx t₀ x₀‖ * G.L_f * δ := by ring
      have hLd : |G.L q.2 u w - G.L x₀ u w| ≤ G.L_L * δ :=
        (G.hL_lip q.2 x₀ u hu w hw).trans (mul_le_mul_of_nonneg_left hy G.hLL)
      have hsplit : (φt q.1 q.2 + isaacsKernel G.f G.L q.2 (φx q.1 q.2) u w) -
          (φt t₀ x₀ + isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w) =
          (φt q.1 q.2 - φt t₀ x₀) +
          (⟪φx q.1 q.2 - φx t₀ x₀, G.f q.2 u w⟫_ℝ +
           ⟪φx t₀ x₀, G.f q.2 u w - G.f x₀ u w⟫_ℝ) -
          (G.L q.2 u w - G.L x₀ u w) := by
        dsimp [isaacsKernel]; rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit]
      calc |(φt q.1 q.2 - φt t₀ x₀) +
            (⟪φx q.1 q.2 - φx t₀ x₀, G.f q.2 u w⟫_ℝ +
             ⟪φx t₀ x₀, G.f q.2 u w - G.f x₀ u w⟫_ℝ) -
            (G.L q.2 u w - G.L x₀ u w)|
          ≤ |φt q.1 q.2 - φt t₀ x₀| +
            (|⟪φx q.1 q.2 - φx t₀ x₀, G.f q.2 u w⟫_ℝ| +
             |⟪φx t₀ x₀, G.f q.2 u w - G.f x₀ u w⟫_ℝ|) +
            |G.L q.2 u w - G.L x₀ u w| := by
              have ha1 := abs_sub
                ((φt q.1 q.2 - φt t₀ x₀) +
                  (⟪φx q.1 q.2 - φx t₀ x₀, G.f q.2 u w⟫_ℝ +
                   ⟪φx t₀ x₀, G.f q.2 u w - G.f x₀ u w⟫_ℝ))
                (G.L q.2 u w - G.L x₀ u w)
              have ha2 := abs_add_le (φt q.1 q.2 - φt t₀ x₀)
                (⟪φx q.1 q.2 - φx t₀ x₀, G.f q.2 u w⟫_ℝ +
                 ⟪φx t₀ x₀, G.f q.2 u w - G.f x₀ u w⟫_ℝ)
              have ha3 := abs_add_le ⟪φx q.1 q.2 - φx t₀ x₀, G.f q.2 u w⟫_ℝ
                ⟪φx t₀ x₀, G.f q.2 u w - G.f x₀ u w⟫_ℝ
              linarith
        _ ≤ δ + (δ * G.M_f + ‖φx t₀ x₀‖ * G.L_f * δ) + G.L_L * δ := by linarith
        _ = K0 * δ := by dsimp [K0]; ring
        _ = ε := mul_div_cancel₀ ε hK0_pos.ne'
  constructor
  · -- **Subsolution**: `φₜ(t₀, x₀) + H⁻(x₀, φₓ(t₀, x₀)) ≤ 0` via compact finite-cover selector!
    intro φ φt φx t₀ x₀ ht₀ _ hφt hφx hφtc hφxc ⟨r, hr, hmax⟩
    by_contra hnot
    push Not at hnot
    set θ : ℝ := φt t₀ x₀ + forwardLowerIsaacs G.f G.L G.uSet G.wSet x₀ (φx t₀ x₀)
    have hθ : 0 < θ := hnot
    -- For every `w ∈ wSet`, pick `u_w ∈ uSet` with `φₜ + K(x₀, φₓ, u_w, w) > θ / 2`:
    have hopen : ∀ w ∈ G.wSet, ∃ u ∈ G.uSet, ∃ O : Set W, IsOpen O ∧ w ∈ O ∧
        ∀ w' ∈ O ∩ G.wSet, θ / 2 < φt t₀ x₀ + isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w' := by
      intro w hw
      have hsup_gt : θ / 2 < φt t₀ x₀ +
          sSup ((fun u ↦ isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w) '' G.uSet) := by
        have hle := csInf_le (hbb_out x₀ (φx t₀ x₀)) ⟨w, hw, rfl⟩
        change forwardLowerIsaacs G.f G.L G.uSet G.wSet x₀ (φx t₀ x₀) ≤ _ at hle
        linarith
      obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ :=
        exists_lt_of_lt_csSup (s := (fun u ↦ isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w) '' G.uSet)
          (G.uSet_ne.image _)
          (show θ / 2 - φt t₀ x₀ <
            sSup ((fun u ↦ isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w) '' G.uSet) by linarith)
      -- Use continuity of `w' ↦ φₜ(t₀, x₀) + K(x₀, φₓ(t₀, x₀), u, w')` on `wSet`:
      have hcont_w : ContinuousOn (fun w' : W ↦
          φt t₀ x₀ + isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w') G.wSet := by
        have hcf : ContinuousOn (fun w' : W ↦ G.f x₀ u w') G.wSet :=
          (G.hf_cont x₀).comp (continuous_const.prodMk continuous_id).continuousOn
            fun w' hw' ↦ ⟨hu, hw'⟩
        have hcL : ContinuousOn (fun w' : W ↦ G.L x₀ u w') G.wSet :=
          (G.hL_cont x₀).comp (continuous_const.prodMk continuous_id).continuousOn
            fun w' hw' ↦ ⟨hu, hw'⟩
        exact continuousOn_const.add ((continuousOn_const.inner hcf).sub hcL)
      have hmem_nhds : (fun w' : W ↦ φt t₀ x₀ + isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w') ⁻¹'
          Ioi (θ / 2) ∈ 𝓝[G.wSet] w :=
        (hcont_w w hw).eventually (Ioi_mem_nhds (show θ / 2 < φt t₀ x₀ +
          isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w by linarith))
      rw [mem_nhdsWithin] at hmem_nhds
      obtain ⟨O, hO_open, hwO, hO_sub⟩ := hmem_nhds
      exact ⟨u, hu, O, hO_open, hwO, fun w' hw' ↦ hO_sub hw'⟩
    obtain ⟨σ, hσ_meas, hσ_mem, hσ_spec⟩ :=
      exists_measurable_selector_of_compact G.uSet_ne G.wSet_compact hopen
    let βstar : (ℝ → W) → (ℝ → U) := fun w s ↦ σ (w s)
    have hβstar_mem : βstar ∈ G.NonantU :=
      ⟨fun _ _ _ _ _ hagree r hr0 hr ↦ by dsimp [βstar]; rw [hagree r hr0 hr],
       fun w hw ↦ ⟨hσ_meas.comp hw.1, fun s ↦ hσ_mem (w s)⟩⟩
    obtain ⟨ρ, hρ_pos, Mφ, hMφ, hbd, herr⟩ := happrox φt φx t₀ x₀ hφtc hφxc (θ / 4) (by linarith)
    set ρ' : ℝ := min ρ (r / 2)
    have hρ'_pos : 0 < ρ' := lt_min hρ_pos (half_pos hr)
    set h : ℝ := min (t₀ / 2) (ρ' / max 1 G.M_f)
    have hmax_pos : 0 < max 1 G.M_f := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hh_pos : 0 < h := lt_min (half_pos ht₀.1) (div_pos hρ'_pos hmax_pos)
    have hh_le_t : h ≤ t₀ := (min_le_left _ _).trans (by linarith [ht₀.1])
    have hhρ' : max 1 G.M_f * h ≤ ρ' := by
      have h1 : h ≤ ρ' / max 1 G.M_f := min_le_right _ _
      exact (le_div_iff₀' hmax_pos).mp h1
    have hhρ : max 1 G.M_f * h ≤ ρ := hhρ'.trans (min_le_left _ _)
    have hdpp := G.ekLowerVal_dpp_exact hh_pos.le hh_le_t x₀
    have hle_sup : G.ekLowerVal t₀ x₀ ≤ sSup ((fun w ↦
        G.runCost h x₀ (βstar w) w + G.ekLowerVal (t₀ - h) (G.state h x₀ (βstar w) w))
        '' G.AdmW) := by
      rw [hdpp]
      have hbd_out : BddBelow ((fun β ↦ sSup ((fun w ↦
          G.runCost h x₀ (β w) w + G.ekLowerVal (t₀ - h) (G.state h x₀ (β w) w)) '' G.AdmW))
          '' G.NonantU) := by
        obtain ⟨w₀, hw₀⟩ := G.admW_nonempty
        refine ⟨-(G.M_L * h + G.M_L * (t₀ - h) + G.M_g), ?_⟩
        rintro _ ⟨β, hβ, rfl⟩
        have hbd_in : BddAbove ((fun w ↦
            G.runCost h x₀ (β w) w + G.ekLowerVal (t₀ - h) (G.state h x₀ (β w) w)) '' G.AdmW) :=
          ⟨G.M_L * h + G.M_L * (t₀ - h) + G.M_g, by
            rintro _ ⟨w, hw, rfl⟩
            have hrc := (le_abs_self _).trans
              (by
                have hbd' := intervalIntegral.norm_integral_le_of_norm_le_const (C := G.M_L)
                  (a := (0 : ℝ)) (b := h) (f := fun s ↦ G.L (G.traj x₀ (β w) w s) (β w s) (w s))
                  fun s _ ↦ by rw [Real.norm_eq_abs]; exact G.hL_bd _ _ ((hβ.2 w hw).2 s) _ (hw.2 s)
                simpa [runCost, Real.norm_eq_abs, abs_of_nonneg hh_pos.le] using hbd' :
                  |G.runCost h x₀ (β w) w| ≤ G.M_L * h)
            have hv := (abs_le.mp (G.ekLowerVal_abs_le (sub_nonneg.mpr hh_le_t)
              (G.state h x₀ (β w) w))).2
            exact (add_le_add hrc hv).trans_eq (by ring)⟩
        have hlo_rc : -(G.M_L * h) ≤ G.runCost h x₀ (β w₀) w₀ := by
          have hbd' := intervalIntegral.norm_integral_le_of_norm_le_const (C := G.M_L)
            (a := (0 : ℝ)) (b := h) (f := fun s ↦ G.L (G.traj x₀ (β w₀) w₀ s) (β w₀ s) (w₀ s))
            fun s _ ↦ by rw [Real.norm_eq_abs]; exact G.hL_bd _ _ ((hβ.2 w₀ hw₀).2 s) _ (hw₀.2 s)
          exact (abs_le.mp
            (by simpa [runCost, Real.norm_eq_abs, abs_of_nonneg hh_pos.le] using hbd')).1
        have hlo_v := (abs_le.mp (G.ekLowerVal_abs_le (sub_nonneg.mpr hh_le_t)
          (G.state h x₀ (β w₀) w₀))).1
        exact (by linarith : -(G.M_L * h + G.M_L * (t₀ - h) + G.M_g) ≤
          G.runCost h x₀ (β w₀) w₀ + G.ekLowerVal (t₀ - h) (G.state h x₀ (β w₀) w₀)).trans
          (le_csSup hbd_in ⟨w₀, hw₀, rfl⟩)
      exact csInf_le hbd_out ⟨βstar, hβstar_mem, rfl⟩
    have hsup_neg : sSup ((fun w ↦
        G.runCost h x₀ (βstar w) w + G.ekLowerVal (t₀ - h) (G.state h x₀ (βstar w) w))
        '' G.AdmW) ≤ G.ekLowerVal t₀ x₀ - (θ / 4) * h := by
      refine csSup_le (G.admW_nonempty.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hu := hβstar_mem.2 w hw
      have hy_ball : ∀ s ∈ Icc 0 h,
          (t₀ - s, G.traj x₀ (βstar w) w s) ∈ Metric.closedBall (t₀, x₀) ρ :=
        fun s hs ↦ by
          rw [Metric.mem_closedBall, Prod.dist_eq]
          refine max_le ?_ ?_
          · rw [Real.dist_eq, show t₀ - s - t₀ = -s by ring, abs_neg, abs_of_nonneg hs.1]
            exact (hs.2.trans (by nlinarith [le_max_left (1 : ℝ) G.M_f])).trans hhρ
          · rw [dist_eq_norm]
            exact ((G.traj_disp_le hs x₀ hu hw).trans
              (mul_le_mul_of_nonneg_left hs.2 G.hMf)).trans
              ((mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) G.M_f) hh_pos.le).trans hhρ)
      have hy_max_mem : (t₀ - h, G.state h x₀ (βstar w) w) ∈
          (Icc 0 T ×ˢ univ) ∩ Metric.ball (t₀, x₀) r := by
        refine ⟨⟨⟨sub_nonneg.mpr hh_le_t, by linarith [ht₀.2]⟩, mem_univ _⟩, ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq, show t₀ - h - t₀ = -h by ring, abs_neg, abs_of_nonneg hh_pos.le]
          calc h ≤ max 1 G.M_f * h := by nlinarith [le_max_left (1 : ℝ) G.M_f]
            _ ≤ ρ' := hhρ'
            _ ≤ r / 2 := min_le_right _ _
            _ < r := half_lt_self hr
        · rw [dist_eq_norm]
          calc ‖G.state h x₀ (βstar w) w - x₀‖
              ≤ G.M_f * h := G.traj_disp_le ⟨hh_pos.le, le_rfl⟩ x₀ hu hw
            _ ≤ max 1 G.M_f * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh_pos.le
            _ ≤ ρ' := hhρ'
            _ ≤ r / 2 := min_le_right _ _
            _ < r := half_lt_self hr
      have hm := hmax hy_max_mem
      change G.ekLowerVal (t₀ - h) (G.state h x₀ (βstar w) w) -
          φ (t₀ - h) (G.state h x₀ (βstar w) w) ≤ G.ekLowerVal t₀ x₀ - φ t₀ x₀ at hm
      obtain ⟨hint_d, hftc⟩ := G.testFun_backward_ftc hφt hφx hφtc hφxc hρ_pos hMφ hbd
        hh_pos.le hhρ hu hw
      have hint_L := G.intervalIntegrable_runCost hh_pos.le x₀ hu hw
      have hcomb : G.runCost h x₀ (βstar w) w + (φ (t₀ - h) (G.state h x₀ (βstar w) w) - φ t₀ x₀) =
          -(∫ s in (0 : ℝ)..h, (φt (t₀ - s) (G.traj x₀ (βstar w) w s) +
            isaacsKernel G.f G.L (G.traj x₀ (βstar w) w s)
              (φx (t₀ - s) (G.traj x₀ (βstar w) w s)) (βstar w s) (w s))) := by
        rw [show (fun s ↦ φt (t₀ - s) (G.traj x₀ (βstar w) w s) +
              isaacsKernel G.f G.L (G.traj x₀ (βstar w) w s)
                (φx (t₀ - s) (G.traj x₀ (βstar w) w s)) (βstar w s) (w s)) =
            (fun s ↦ (φt (t₀ - s) (G.traj x₀ (βstar w) w s) +
                ⟪φx (t₀ - s) (G.traj x₀ (βstar w) w s),
                  G.f (G.traj x₀ (βstar w) w s) (βstar w s) (w s)⟫_ℝ) -
              G.L (G.traj x₀ (βstar w) w s) (βstar w s) (w s)) by
          funext s; dsimp [isaacsKernel]; ring]
        rw [intervalIntegral.integral_sub hint_d hint_L, hftc]
        unfold runCost state; ring
      have hint_lb : (θ / 4) * h ≤ ∫ s in (0 : ℝ)..h, (φt (t₀ - s) (G.traj x₀ (βstar w) w s) +
          isaacsKernel G.f G.L (G.traj x₀ (βstar w) w s)
            (φx (t₀ - s) (G.traj x₀ (βstar w) w s)) (βstar w s) (w s)) := by
        have hint_k : IntervalIntegrable (fun s ↦ φt (t₀ - s) (G.traj x₀ (βstar w) w s) +
            isaacsKernel G.f G.L (G.traj x₀ (βstar w) w s)
              (φx (t₀ - s) (G.traj x₀ (βstar w) w s)) (βstar w s) (w s)) volume 0 h := by
          convert hint_d.sub hint_L using 1; funext s; dsimp [isaacsKernel]; ring
        calc (θ / 4) * h = ∫ _ in (0 : ℝ)..h, (θ / 4) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
          _ ≤ _ := intervalIntegral.integral_mono_on hh_pos.le intervalIntegrable_const hint_k
              fun s hs ↦ by
                have hsp := hσ_spec (w s) (hw.2 s)
                have her :=
                  (abs_le.mp (herr _ (hy_ball s hs) (βstar w s) (hu.2 s) (w s) (hw.2 s))).1
                dsimp [βstar] at her ⊢; linarith
      dsimp only; linarith
    have : (θ / 4) * h ≤ 0 := by linarith
    nlinarith
  · -- **Supersolution**: `0 ≤ φₜ(t₀, x₀) + H⁻(x₀, φₓ(t₀, x₀))` via constant `w₀`, `ε`-opt `β`.
    intro φ φt φx t₀ x₀ ht₀ _ hφt hφx hφtc hφxc ⟨r, hr, hmin⟩
    suffices -φt t₀ x₀ ≤ forwardLowerIsaacs G.f G.L G.uSet G.wSet x₀ (φx t₀ x₀) by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    suffices -φt t₀ x₀ - ε ≤ forwardLowerIsaacs G.f G.L G.uSet G.wSet x₀ (φx t₀ x₀) by linarith
    refine le_csInf (G.wSet_ne.image _) ?_
    rintro _ ⟨w₀, hw₀, rfl⟩
    obtain ⟨ρ, hρ_pos, Mφ, hMφ, hbd, herr⟩ := happrox φt φx t₀ x₀ hφtc hφxc (ε / 2) (half_pos hε)
    set ρ' : ℝ := min ρ (r / 2)
    have hρ'_pos : 0 < ρ' := lt_min hρ_pos (half_pos hr)
    set h : ℝ := min (t₀ / 2) (ρ' / max 1 G.M_f)
    have hmax_pos : 0 < max 1 G.M_f := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hh_pos : 0 < h := lt_min (half_pos ht₀.1) (div_pos hρ'_pos hmax_pos)
    have hh_le_t : h ≤ t₀ := (min_le_left _ _).trans (by linarith [ht₀.1])
    have hhρ' : max 1 G.M_f * h ≤ ρ' := (le_div_iff₀' hmax_pos).mp (min_le_right _ _)
    have hhρ : max 1 G.M_f * h ≤ ρ := hhρ'.trans (min_le_left _ _)
    have hdpp := G.ekLowerVal_dpp_exact hh_pos.le hh_le_t x₀
    have hlt : G.ekLowerVal t₀ x₀ < G.ekLowerVal t₀ x₀ + (ε / 2) * h := by
      have : 0 < (ε / 2) * h := mul_pos (half_pos hε) hh_pos; linarith
    rw [hdpp] at hlt
    obtain ⟨_, ⟨β, hβ, rfl⟩, hβ_lt⟩ := exists_lt_of_csInf_lt (G.nonantU_nonempty.image _) hlt
    let wconst : ℝ → W := fun _ ↦ w₀
    have hwc_adm : wconst ∈ G.AdmW := ⟨measurable_const, fun _ ↦ hw₀⟩
    have hu_adm : β wconst ∈ G.AdmU := hβ.2 wconst hwc_adm
    have hbd_in : BddAbove ((fun w ↦
        G.runCost h x₀ (β w) w + G.ekLowerVal (t₀ - h) (G.state h x₀ (β w) w)) '' G.AdmW) :=
      ⟨G.M_L * h + G.M_L * (t₀ - h) + G.M_g, by
        rintro _ ⟨w, hw, rfl⟩
        have hrc := (le_abs_self _).trans
          (by
            have hbd' := intervalIntegral.norm_integral_le_of_norm_le_const (C := G.M_L)
              (a := (0 : ℝ)) (b := h) (f := fun s ↦ G.L (G.traj x₀ (β w) w s) (β w s) (w s))
              fun s _ ↦ by rw [Real.norm_eq_abs]; exact G.hL_bd _ _ ((hβ.2 w hw).2 s) _ (hw.2 s)
            simpa [runCost, Real.norm_eq_abs, abs_of_nonneg hh_pos.le] using hbd' :
              |G.runCost h x₀ (β w) w| ≤ G.M_L * h)
        have hv := (abs_le.mp (G.ekLowerVal_abs_le (sub_nonneg.mpr hh_le_t)
          (G.state h x₀ (β w) w))).2
        exact (add_le_add hrc hv).trans_eq (by ring)⟩
    have hval_le : G.runCost h x₀ (β wconst) wconst +
        G.ekLowerVal (t₀ - h) (G.state h x₀ (β wconst) wconst) ≤
        G.ekLowerVal t₀ x₀ + (ε / 2) * h := by
      rw [← hdpp] at hβ_lt
      exact (le_csSup hbd_in ⟨wconst, hwc_adm, rfl⟩).trans hβ_lt.le
    have hy_ball : ∀ s ∈ Icc 0 h,
        (t₀ - s, G.traj x₀ (β wconst) wconst s) ∈ Metric.closedBall (t₀, x₀) ρ :=
      fun s hs ↦ by
        rw [Metric.mem_closedBall, Prod.dist_eq]
        refine max_le ?_ ?_
        · rw [Real.dist_eq, show t₀ - s - t₀ = -s by ring, abs_neg, abs_of_nonneg hs.1]
          exact (hs.2.trans (by nlinarith [le_max_left (1 : ℝ) G.M_f])).trans hhρ
        · rw [dist_eq_norm]
          exact ((G.traj_disp_le hs x₀ hu_adm hwc_adm).trans
            (mul_le_mul_of_nonneg_left hs.2 G.hMf)).trans
            ((mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) G.M_f) hh_pos.le).trans hhρ)
    have hy_min_mem : (t₀ - h, G.state h x₀ (β wconst) wconst) ∈
        (Icc 0 T ×ˢ univ) ∩ Metric.ball (t₀, x₀) r := by
      refine ⟨⟨⟨sub_nonneg.mpr hh_le_t, by linarith [ht₀.2]⟩, mem_univ _⟩, ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, show t₀ - h - t₀ = -h by ring, abs_neg, abs_of_nonneg hh_pos.le]
        calc h ≤ max 1 G.M_f * h := by nlinarith [le_max_left (1 : ℝ) G.M_f]
          _ ≤ ρ' := hhρ'
          _ ≤ r / 2 := min_le_right _ _
          _ < r := half_lt_self hr
      · rw [dist_eq_norm]
        calc ‖G.state h x₀ (β wconst) wconst - x₀‖ ≤ G.M_f * h :=
              G.traj_disp_le ⟨hh_pos.le, le_rfl⟩ x₀ hu_adm hwc_adm
          _ ≤ max 1 G.M_f * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh_pos.le
          _ ≤ ρ' := hhρ'
          _ ≤ r / 2 := min_le_right _ _
          _ < r := half_lt_self hr
    have hm := hmin hy_min_mem
    change G.ekLowerVal t₀ x₀ - φ t₀ x₀ ≤
      G.ekLowerVal (t₀ - h) (G.state h x₀ (β wconst) wconst) -
      φ (t₀ - h) (G.state h x₀ (β wconst) wconst) at hm
    obtain ⟨hint_d, hftc⟩ := G.testFun_backward_ftc hφt hφx hφtc hφxc hρ_pos hMφ hbd
      hh_pos.le hhρ hu_adm hwc_adm
    have hint_L := G.intervalIntegrable_runCost hh_pos.le x₀ hu_adm hwc_adm
    have hint_k : IntervalIntegrable (fun s ↦ φt (t₀ - s) (G.traj x₀ (β wconst) wconst s) +
        isaacsKernel G.f G.L (G.traj x₀ (β wconst) wconst s)
          (φx (t₀ - s) (G.traj x₀ (β wconst) wconst s)) (β wconst s) (wconst s)) volume 0 h := by
      convert hint_d.sub hint_L using 1; funext s; dsimp [isaacsKernel]; ring
    have hint_eq : G.runCost h x₀ (β wconst) wconst +
        (φ (t₀ - h) (G.state h x₀ (β wconst) wconst) - φ t₀ x₀) =
        -(∫ s in (0 : ℝ)..h, (φt (t₀ - s) (G.traj x₀ (β wconst) wconst s) +
          isaacsKernel G.f G.L (G.traj x₀ (β wconst) wconst s)
            (φx (t₀ - s) (G.traj x₀ (β wconst) wconst s)) (β wconst s) (wconst s))) := by
      rw [show (fun s ↦ φt (t₀ - s) (G.traj x₀ (β wconst) wconst s) +
            isaacsKernel G.f G.L (G.traj x₀ (β wconst) wconst s)
              (φx (t₀ - s) (G.traj x₀ (β wconst) wconst s)) (β wconst s) (wconst s)) =
          (fun s ↦ (φt (t₀ - s) (G.traj x₀ (β wconst) wconst s) +
              ⟪φx (t₀ - s) (G.traj x₀ (β wconst) wconst s),
                G.f (G.traj x₀ (β wconst) wconst s) (β wconst s) (wconst s)⟫_ℝ) -
            G.L (G.traj x₀ (β wconst) wconst s) (β wconst s) (wconst s)) by
        funext s; dsimp [isaacsKernel]; ring]
      rw [intervalIntegral.integral_sub hint_d hint_L, hftc]
      unfold runCost state; ring
    set csup := φt t₀ x₀ +
      sSup ((fun u ↦ isaacsKernel G.f G.L x₀ (φx t₀ x₀) u w₀) '' G.uSet) + ε / 2
    have hint_ub : (∫ s in (0 : ℝ)..h, (φt (t₀ - s) (G.traj x₀ (β wconst) wconst s) +
        isaacsKernel G.f G.L (G.traj x₀ (β wconst) wconst s)
          (φx (t₀ - s) (G.traj x₀ (β wconst) wconst s)) (β wconst s) (wconst s))) ≤ csup * h := by
      calc _ ≤ ∫ _ in (0 : ℝ)..h, csup :=
            intervalIntegral.integral_mono_on hh_pos.le hint_k intervalIntegrable_const
              fun s hs ↦ by
                have her := (abs_le.mp (herr _ (hy_ball s hs) (β wconst s) (hu_adm.2 s)
                  w₀ hw₀)).2
                have hsup := le_csSup (hba x₀ (φx t₀ x₀) w₀ hw₀) ⟨β wconst s, hu_adm.2 s, rfl⟩
                dsimp [wconst, csup] at her ⊢; linarith
        _ = csup * h := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hmul : -(ε / 2) * h ≤ csup * h := by linarith
    have hdiv : -(ε / 2) ≤ csup := by nlinarith
    dsimp [csup] at hdiv; linarith

/-- **Exact Evans–Souganidis (1984) Theorem 3.1 — Upper Value DPP over measurable controls!**
Proved by exact sign-flip duality `G.dual`. Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.1 (Upper value DPP)"]
theorem ekUpperVal_dpp_exact {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : H) :
    G.ekUpperVal t x =
      sSup ((fun α ↦ sInf ((fun u ↦
        G.runCost h x u (α u) + G.ekUpperVal (t - h) (G.state h x u (α u))) '' G.AdmU))
        '' G.NonantW) := by
  have hsSup_neg_img : ∀ s : Set ℝ, sSup (Neg.neg '' s) = -sInf s := fun s ↦ by
    have : Neg.neg '' s = -s := by ext a; simp [Set.mem_neg]
    rw [this, Real.sSup_neg]
  have hsInf_neg_img : ∀ s : Set ℝ, sInf (Neg.neg '' s) = -sSup s := fun s ↦ by
    have : Neg.neg '' s = -s := by ext a; simp [Set.mem_neg]
    rw [this, Real.sInf_neg]
  have hdual_traj := G.dual_traj
  have hdpp := G.dual.ekLowerVal_dpp_exact hh ht x
  rw [G.dual_ekLowerVal_eq_neg (hh.trans ht) x] at hdpp
  have hinner : ∀ α : (ℝ → U) → (ℝ → W),
      sSup ((fun u ↦ G.dual.runCost h x (α u) u +
        G.dual.ekLowerVal (t - h) (G.dual.state h x (α u) u)) '' G.dual.AdmW) =
      -sInf ((fun u ↦ G.runCost h x u (α u) +
        G.ekUpperVal (t - h) (G.state h x u (α u))) '' G.AdmU) := fun α ↦ by
    have hset : (fun u ↦ G.dual.runCost h x (α u) u +
        G.dual.ekLowerVal (t - h) (G.dual.state h x (α u) u)) '' G.dual.AdmW =
      Neg.neg '' ((fun u ↦ G.runCost h x u (α u) +
        G.ekUpperVal (t - h) (G.state h x u (α u))) '' G.AdmU) := by
      rw [Set.image_image]; ext a; simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, hu, ?_⟩
        rw [G.dual_ekLowerVal_eq_neg (sub_nonneg.mpr ht)]
        unfold runCost state
        rw [hdual_traj h x u (α u)]
        have hint : (∫ s in (0 : ℝ)..h, G.dual.L (G.dual.traj x (α u) u s) (α u s) (u s)) =
            -(∫ s in (0 : ℝ)..h, G.L (G.traj x u (α u) s) (u s) (α u s)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
          rw [hdual_traj s x u (α u)]; rfl
        rw [hint]; ring
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, hu, ?_⟩
        rw [G.dual_ekLowerVal_eq_neg (sub_nonneg.mpr ht)]
        unfold runCost state
        rw [hdual_traj h x u (α u)]
        have hint : (∫ s in (0 : ℝ)..h, G.dual.L (G.dual.traj x (α u) u s) (α u s) (u s)) =
            -(∫ s in (0 : ℝ)..h, G.L (G.traj x u (α u) s) (u s) (α u s)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
          rw [hdual_traj s x u (α u)]; rfl
        rw [hint]; ring
    rw [hset, hsSup_neg_img]
  have houter : ((fun α ↦ sSup ((fun u ↦ G.dual.runCost h x (α u) u +
        G.dual.ekLowerVal (t - h) (G.dual.state h x (α u) u)) '' G.dual.AdmW)) ''
        G.dual.NonantU) =
      Neg.neg '' ((fun α ↦ sInf ((fun u ↦ G.runCost h x u (α u) +
        G.ekUpperVal (t - h) (G.state h x u (α u))) '' G.AdmU)) '' G.NonantW) := by
    rw [Set.image_image]; ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, (hinner α).symm⟩
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, hinner α⟩
  rw [houter, hsInf_neg_img] at hdpp
  linarith

/-- **Unconditional Evans–Souganidis (1984) Theorem 3.2 — Upper Value Viscosity Solution!**
Proved by exact sign-flip duality from `G.dual.ekLowerVal_isLocalSolutionOn`.
**ZERO `hdpp`, ZERO `hsub`, ZERO `hsup`!** Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2 (Unconditional upper Isaacs solution)"]
theorem ekUpperVal_isLocalSolutionOn (T : ℝ) :
    IsLocalSolutionOn (fun x _ p ↦ forwardUpperIsaacs G.f G.L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekUpperVal := by
  have hdual_ham : ∀ x p : H,
      forwardLowerIsaacs G.dual.f G.dual.L G.dual.uSet G.dual.wSet x (-p) =
      -forwardUpperIsaacs G.f G.L G.uSet G.wSet x p := fun x p ↦ by
    unfold forwardLowerIsaacs forwardUpperIsaacs
    have hker : ∀ u w, isaacsKernel G.dual.f G.dual.L x (-p) w u = -isaacsKernel G.f G.L x p u w :=
      fun u w ↦ by dsimp [isaacsKernel, dual]; rw [inner_neg_left]; ring
    have hset_in : ∀ u, (fun w ↦ isaacsKernel G.dual.f G.dual.L x (-p) w u) '' G.dual.uSet =
        -((fun w ↦ isaacsKernel G.f G.L x p u w) '' G.wSet) := fun u ↦ by
      ext a; simp only [Set.mem_image, Set.mem_neg]
      constructor
      · rintro ⟨w, hw, he⟩; exact ⟨w, hw, by rw [hker] at he; linarith⟩
      · rintro ⟨w, hw, he⟩; exact ⟨w, hw, by rw [hker]; linarith⟩
    have hset_out : (fun u ↦ sSup ((fun w ↦ isaacsKernel G.dual.f G.dual.L x (-p) w u) ''
          G.dual.uSet)) '' G.dual.wSet =
        -((fun u ↦ sInf ((fun w ↦ isaacsKernel G.f G.L x p u w) '' G.wSet)) '' G.uSet) := by
      ext a; simp only [Set.mem_image, Set.mem_neg]
      constructor
      · rintro ⟨u, hu, he⟩
        exact ⟨u, hu, by rw [hset_in u, Real.sSup_neg] at he; linarith⟩
      · rintro ⟨u, hu, he⟩
        exact ⟨u, hu, by rw [hset_in u, Real.sSup_neg]; linarith⟩
    rw [hset_out, Real.sInf_neg]
  have hsol := G.dual.ekLowerVal_isLocalSolutionOn T
  constructor
  · -- Subsolution of `V⁺` from supersolution of `G.dual.ekLowerVal = -V⁺`
    intro φ φt φx t₀ x₀ ht₀ hx₀ hφt hφx hφtc hφxc ⟨r, hr, hmax⟩
    have hmin : ∃ r' > 0, IsMinOn (fun q : ℝ × H ↦ G.dual.ekLowerVal q.1 q.2 - (-φ q.1 q.2))
        (Icc 0 T ×ˢ univ ∩ Metric.ball (t₀, x₀) r') (t₀, x₀) := by
      refine ⟨r, hr, fun q hq ↦ ?_⟩
      have hm := hmax hq
      change G.ekUpperVal q.1 q.2 - φ q.1 q.2 ≤ G.ekUpperVal t₀ x₀ - φ t₀ x₀ at hm
      change G.dual.ekLowerVal t₀ x₀ - -φ t₀ x₀ ≤ G.dual.ekLowerVal q.1 q.2 - -φ q.1 q.2
      rw [G.dual_ekLowerVal_eq_neg ht₀.1.le x₀, G.dual_ekLowerVal_eq_neg hq.1.1.1 q.2]
      linarith
    have hsup := hsol.2 (fun t x ↦ -φ t x) (fun t x ↦ -φt t x) (fun t x ↦ -φx t x) t₀ x₀ ht₀ hx₀
      (fun t x ↦ (hφt t x).neg)
      (fun t x ↦ ((hφx t x).neg).congr_fderiv (by simp [map_neg]))
      hφtc.neg hφxc.neg hmin
    dsimp only at hsup ⊢
    rw [hdual_ham x₀ (φx t₀ x₀)] at hsup
    linarith
  · -- Supersolution of `V⁺` from subsolution of `G.dual.ekLowerVal = -V⁺`
    intro φ φt φx t₀ x₀ ht₀ hx₀ hφt hφx hφtc hφxc ⟨r, hr, hmin⟩
    have hmax : ∃ r' > 0, IsMaxOn (fun q : ℝ × H ↦ G.dual.ekLowerVal q.1 q.2 - (-φ q.1 q.2))
        (Icc 0 T ×ˢ univ ∩ Metric.ball (t₀, x₀) r') (t₀, x₀) := by
      refine ⟨r, hr, fun q hq ↦ ?_⟩
      have hm := hmin hq
      change G.ekUpperVal t₀ x₀ - φ t₀ x₀ ≤ G.ekUpperVal q.1 q.2 - φ q.1 q.2 at hm
      change G.dual.ekLowerVal q.1 q.2 - -φ q.1 q.2 ≤ G.dual.ekLowerVal t₀ x₀ - -φ t₀ x₀
      rw [G.dual_ekLowerVal_eq_neg ht₀.1.le x₀, G.dual_ekLowerVal_eq_neg hq.1.1.1 q.2]
      linarith
    have hsub := hsol.1 (fun t x ↦ -φ t x) (fun t x ↦ -φt t x) (fun t x ↦ -φx t x) t₀ x₀ ht₀ hx₀
      (fun t x ↦ (hφt t x).neg)
      (fun t x ↦ ((hφx t x).neg).congr_fderiv (by simp [map_neg]))
      hφtc.neg hφxc.neg hmax
    dsimp only at hsub ⊢
    rw [hdual_ham x₀ (φx t₀ x₀)] at hsub
    linarith

end ODEGameData

/-- **Unconditional multidimensional viscosity solution theorem for `ekLowerVal`**
(ZERO `hdpp`, ZERO `hsub`, ZERO `hsup` hypotheses!):
directly derived from the exact Elliott–Kalton DPP, ODE dynamics, Grönwall stability, and
compactness of the control sets on any real Hilbert space `H`. Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2 (Unconditional lower Isaacs solution)"]
theorem lowerValue_isLocalSolutionOn_unconditional
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData H U W) (T : ℝ) :
    IsLocalSolutionOn (fun x _ p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekLowerVal :=
  G.ekLowerVal_isLocalSolutionOn T

/-- **Unconditional multidimensional viscosity solution theorem for `ekUpperVal`**
(ZERO `hdpp`, ZERO `hsub`, ZERO `hsup` hypotheses!):
directly derived via exact duality from `lowerValue_isLocalSolutionOn_unconditional`.
Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2 (Unconditional Isaacs viscosity solution)"]
theorem upperValue_isLocalSolutionOn_unconditional
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData H U W) (T : ℝ) :
    IsLocalSolutionOn (fun x _ p ↦ forwardUpperIsaacs G.f G.L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekUpperVal :=
  G.ekUpperVal_isLocalSolutionOn T

/-- Finite-dimensional `ℝ^d` corollary of `lowerValue_isLocalSolutionOn_unconditional`,
matching Bardi–Capuzzo-Dolcetta Chapter VIII, Theorem 3.2 (lower value viscosity solution).
Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2 (Lower Isaacs solution on ℝ^d)"]
theorem lowerValue_isLocalSolutionOn_eucl
    {d : ℕ} {U W : Type*}
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData (EuclideanSpace ℝ (Fin d)) U W) (T : ℝ) :
    IsLocalSolutionOn (fun x _ p ↦ forwardLowerIsaacs G.f G.L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekLowerVal :=
  lowerValue_isLocalSolutionOn_unconditional G T

/-- Finite-dimensional `ℝ^d` corollary of `upperValue_isLocalSolutionOn_unconditional`,
matching Bardi–Capuzzo-Dolcetta Chapter VIII, Theorem 3.2 (upper value viscosity solution).
Ref: [bardi1997]. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2 (Upper Isaacs solution on ℝ^d)"]
theorem upperValue_isLocalSolutionOn_eucl
    {d : ℕ} {U W : Type*}
    [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : ODEGameData (EuclideanSpace ℝ (Fin d)) U W) (T : ℝ) :
    IsLocalSolutionOn (fun x _ p ↦ forwardUpperIsaacs G.f G.L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.ekUpperVal :=
  upperValue_isLocalSolutionOn_unconditional G T

attribute [nolint defsWithUnderscore]
  ODEGameData.M_f ODEGameData.L_f ODEGameData.M_L
  ODEGameData.L_L ODEGameData.M_g ODEGameData.L_g

end OptimizationDynamics.Game.Differential.ElliottKaltonDPP
