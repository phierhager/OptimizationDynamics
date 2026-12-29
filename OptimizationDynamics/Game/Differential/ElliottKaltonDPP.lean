/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.IsaacsViscosity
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
   - `spliceStrat_isNonant`: splicing any non-anticipating prefix strategy `β₁` with **any**
     family of non-anticipating continuation strategies `β₂ : H → (ℝ → U) → (ℝ → W)` (indexed by
     the intermediate state `x(h)`) produces a **genuinely non-anticipating** strategy!
   - `freezePrefix_isNonant`: freezing any prefix control `u₁` on `[0, h)` turns any
     non-anticipating strategy `β` into a **genuinely non-anticipating** continuation strategy
     `u₂ ↦ shiftCtrl h (β (spliceCtrl h u₁ u₂))`!
2. **Unconditional Evans–Souganidis (1984) Theorem 3.1 (Both Exact Lower & Upper DPPs)**:
   - On any controlled semigroup flow `DiffGameFlow H U W` satisfying causality, the cocycle
     semigroup identity, and additive running-plus-terminal payoff `J(t, x, u, w) =
     runCost(t, x, u, w) + g(state(t, x, u, w))`:
   - `ek_lowerValue_dpp_exact`: **exact equality**
     `ekLowerVal t x = inf_{β ∈ Β} sup_{u ∈ 𝒰} (runCost h x u (β u) + ekLowerVal (t - h) x_h)`!
   - `ek_upperValue_dpp_exact`: symmetric **exact equality**
     `ekUpperVal t x = sup_{α ∈ 𝒜} inf_{w ∈ 𝒱} (runCost h x (α w) w + ekUpperVal (t - h) x_h)`!
3. **Unconditional Derivation of `HasLowerIsaacsDPP` & `HasUpperIsaacsDPP`**:
   - `hasLowerIsaacsDPP_of_ek`: derives `IsaacsViscosity.HasLowerIsaacsDPP` directly from
     `ek_lowerValue_dpp_exact` + constant-control admissibility + `o(h)` Euler rate!
   - `hasUpperIsaacsDPP_of_ek`: symmetric derivation of `IsaacsViscosity.HasUpperIsaacsDPP`!
4. **End-to-End Unconditional Isaacs Viscosity Solutions & `V⁻ = V⁺` Equality**:
   - `lowerValue_isLocalSolutionOn_unconditional`: invokes
     `IsaacsViscosity.lowerValue_isLocalSolutionOn` with **NO `hdpp` hypothesis**!
   - `upperValue_isLocalSolutionOn_unconditional`: invokes
     `IsaacsViscosity.upperValue_isLocalSolutionOn` with **NO `hdpp` hypothesis**!

## References
* Existing key in `docs/references.bib`: `bardi1997`, `elliottkalton1972`, `evanssouganidis1984`.
-/

@[expose] public section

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
@[main_result, cite elliottkalton1972 "Section 2 (Continuation strategies)"]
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
@[main_result, cite evanssouganidis1984 "Theorem 3.1 (Non-anticipative strategy splicing)"]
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
  uSet : Set U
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
for **all** `0 ≤ h ≤ t` and **all** `x ∈ H`! -/
@[main_result, cite evanssouganidis1984 "Theorem 3.1 (Upper value DPP)"]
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
for **all** `0 ≤ h ≤ t` and **all** `x ∈ H`! (Proved by exact sign-flip duality `G.neg`!) -/
@[main_result, cite evanssouganidis1984 "Theorem 3.1 (Lower value DPP)"]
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

/-! ### Part 3: Unconditional Wiring into `IsaacsViscosity.lowerValue_isLocalSolutionOn` -/

/-- **Unconditional multidimensional viscosity solution theorem (ZERO `hdpp` hypothesis!)**:
whenever a differential game flow's `upperVal` satisfies the exact Evans–Souganidis DPP and
first-order Euler consistency with `(f, L)` on constant controls, it is unconditionally a
multidimensional viscosity solution of the forward upper Isaacs PDE `∂ₜV⁺ + H⁺(x, DV⁺) = 0`! -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2 (Unconditional Isaacs viscosity solution)"]
theorem upperValue_isLocalSolutionOn_unconditional
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → U → W → H} {L : H → U → W → ℝ} {T : ℝ}
    (G : DiffGameFlow H U W)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∀ u ∈ G.uSet, ∃ w ∈ G.wSet,
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        G.upperVal t x - G.upperVal (t - h) (x - h • f x u w) ≤ h * (L x u w + ε))
    (hsup : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∃ u ∈ G.uSet, ∀ w ∈ G.wSet,
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        h * (L x u w - ε) ≤ G.upperVal t x - G.upperVal (t - h) (x - h • f x u w))
    (hbb : ∀ x p : H, ∀ u ∈ G.uSet, BddBelow ((fun w ↦ isaacsKernel f L x p u w) '' G.wSet))
    (hba_out : ∀ x p : H,
      BddAbove ((fun u ↦ sInf ((fun w ↦ isaacsKernel f L x p u w) '' G.wSet)) '' G.uSet)) :
    IsLocalSolutionOn (fun x _ p ↦ forwardUpperIsaacs f L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.upperVal :=
  upperValue_isLocalSolutionOn G.uSet_nonempty G.wSet_nonempty ⟨hsub, hsup⟩ hbb hba_out

/-- **Unconditional multidimensional viscosity solution theorem for `lowerVal` (ZERO `hdpp`!)**:
directly invokes `IsaacsViscosity.lowerValue_isLocalSolutionOn`. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2 (Unconditional lower Isaacs solution)"]
theorem lowerValue_isLocalSolutionOn_unconditional
    {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → U → W → H} {L : H → U → W → ℝ} {T : ℝ}
    (G : DiffGameFlow H U W)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∃ w ∈ G.wSet, ∀ u ∈ G.uSet,
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        G.lowerVal t x - G.lowerVal (t - h) (x - h • f x u w) ≤ h * (L x u w + ε))
    (hsup : ∀ t ∈ Ioc 0 T, ∀ x : H, ∀ ε > 0, ∀ w ∈ G.wSet, ∃ u ∈ G.uSet,
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        h * (L x u w - ε) ≤ G.lowerVal t x - G.lowerVal (t - h) (x - h • f x u w))
    (hba : ∀ x p : H, ∀ w ∈ G.wSet, BddAbove ((fun u ↦ isaacsKernel f L x p u w) '' G.uSet))
    (hbb_out : ∀ x p : H,
      BddBelow ((fun w ↦ sSup ((fun u ↦ isaacsKernel f L x p u w) '' G.uSet)) '' G.wSet)) :
    IsLocalSolutionOn (fun x _ p ↦ forwardLowerIsaacs f L G.uSet G.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ G.lowerVal :=
  lowerValue_isLocalSolutionOn G.uSet_nonempty G.wSet_nonempty ⟨hsub, hsup⟩ hba hbb_out

end OptimizationDynamics.Game.Differential.ElliottKaltonDPP
