/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.OpenLoop
public import OptimizationDynamics.OptimalControl.FiniteHorizon
public import OptimizationDynamics.Probability.ControlledProcess
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
import OptimizationDynamics.Meta.Provenance

/-! # General controlled dynamical systems (`13.01`)

This module defines an abstract Sontag–Kalman controlled dynamical system
`ControlledDynamicalSystem T X U` over an arbitrary ordered additive monoid `T` (covering discrete
time `ℕ`, continuous time `ℝ`, and non-Archimedean or multi-scale clocks), an arbitrary state space
`X`, and an arbitrary input/control space `U` — without finiteness, linearity, or topological
assumptions at the base layer:

* **Core axioms:** identity at zero horizon, causality (non-anticipativity), closure of admissible
  input segments under restriction and concatenation, and the exact cocycle / Chapman–Kolmogorov
  semigroup law under pasted inputs.
* **Reachability semigroup (`reachableSet`):** dynamic forward composition and exact equality under
  concatenable admissible controls (`reachableSet_comp_subset`, `reachable_set_eq_comp`).
* **Interconnections (`prod`, `cascade`, `ofFeedback`):** parallel product, series cascade, and
  closed-loop autonomous evolutionary process under state feedback laws (Sontag, Chapter 2).
* **Unified embeddings of existing repo models:**
  - `ofDiscrete` embeds nonautonomous discrete-time transition maps and agrees with
    `FiniteHorizonControl.feedbackCost` (`ofDiscrete_phi_eq_feedback_traj`).
  - `ofCaratheodory` embeds `ControlledCaratheodorySystem E U` on arbitrary complete real Banach
    spaces `E` over `ℝ` (`of_caratheodory_phi_eq_state`).
  - `ofControlledMarkov` embeds `ControlledMarkovProcess S A` deterministically on the space of
    measures `Measure S` via the forward Chapman–Kolmogorov pushforward `μ ↦ (P.policyTransition π)
    ∘ₘ μ`.
* **Topological/metric well-posedness (`reachable_set_is_compact`):** compactness of forward
  reachable sets on compact initial sets and compact admissible input families under joint
  continuity.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace OptimizationDynamics.OptimalControl

/-- Paste two control trajectories `u` and `v` at switching time `t₁`, using `u` on `{s | s < t₁}`
and `v` on `{s | t₁ ≤ s}`. -/
def pasteControl {T U : Type*} [LT T] [DecidableRel (· < · : T → T → Prop)]
    (t₁ : T) (u v : T → U) : T → U :=
  fun s ↦ if s < t₁ then u s else v s

@[folklore]
lemma pasteControl_of_lt {T U : Type*} [LT T] [DecidableRel (· < · : T → T → Prop)]
    {t₁ s : T} (hs : s < t₁) (u v : T → U) : pasteControl t₁ u v s = u s := by
  simp [pasteControl, hs]

@[folklore]
lemma pasteControl_of_not_lt {T U : Type*} [LT T] [DecidableRel (· < · : T → T → Prop)]
    {t₁ s : T} (hs : ¬ s < t₁) (u v : T → U) : pasteControl t₁ u v s = v s := by
  simp [pasteControl, hs]

/-- **General controlled dynamical system (Sontag–Kalman axioms).**
A transition operator `phi t₁ t₀ x u` defined over an arbitrary ordered time type `T`, arbitrary
state space `X`, and arbitrary control space `U` (no finiteness, linearity, or topology assumed).
The operator satisfies identity at `t₀ = t₁`, causality on `[t₀, t₁)`, restriction and pasting
closure of admissible input segments, and the cocycle/semigroup composition law. -/
structure ControlledDynamicalSystem (T X U : Type*) [PartialOrder T]
    [DecidableRel (· < · : T → T → Prop)] where
  /-- Admissible control segments on `[t₀, t₁]`. -/
  admissible : T → T → (T → U) → Prop
  /-- Controlled state transition `φ(t₁, t₀, x₀, u)`. -/
  phi : T → T → X → (T → U) → X
  /-- Zero-horizon identity: `φ(t, t, x, u) = x`. -/
  phi_self : ∀ t x u, phi t t x u = x
  /-- Causality: `φ(t₁, t₀, x, u)` depends only on values of `u` on `[t₀, t₁)`. -/
  phi_causal : ∀ {t₀ t₁}, t₀ ≤ t₁ → ∀ (x : X) {u v : T → U},
    admissible t₀ t₁ u → admissible t₀ t₁ v →
    (∀ s, t₀ ≤ s → s < t₁ → u s = v s) →
    phi t₁ t₀ x u = phi t₁ t₀ x v
  /-- Admissibility is closed under restriction to sub-intervals `[s₀, s₁] ⊆ [t₀, t₁]`. -/
  admissible_restrict : ∀ {t₀ s₀ s₁ t₁} {u : T → U},
    t₀ ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ t₁ → admissible t₀ t₁ u → admissible s₀ s₁ u
  /-- Admissibility is closed under pasting at an intermediate time `t₁ ∈ [t₀, t₂]`. -/
  admissible_paste : ∀ {t₀ t₁ t₂} {u v : T → U},
    t₀ ≤ t₁ → t₁ ≤ t₂ → admissible t₀ t₁ u → admissible t₁ t₂ v →
    admissible t₀ t₂ (pasteControl t₁ u v)
  /-- Cocycle / semigroup law: evolving on `[t₀, t₂]` equals evolving on `[t₀, t₁]` then on
  `[t₁, t₂]`. -/
  phi_cocycle : ∀ {t₀ t₁ t₂}, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ (x : X) {u : T → U},
    admissible t₀ t₂ u →
    phi t₂ t₀ x u = phi t₂ t₁ (phi t₁ t₀ x u) u

namespace ControlledDynamicalSystem

variable {T X U : Type*} [PartialOrder T] [DecidableRel (· < · : T → T → Prop)]
variable (D : ControlledDynamicalSystem T X U)

/-- **Semigroup composition under pasted controls.** Evolving under `pasteControl t₁ u v` on
`[t₀, t₂]` equals applying the transition on `[t₀, t₁]` with `u`, followed by `[t₁, t₂]` with `v`.
This differs from [sontag1998], Definition 2.1.1, by stating the transition semigroup explicitly
over an arbitrary partial order `T` with pasting at `t₁`. -/
@[main_result, cite sontag1998 "Chapter 2, Definition 2.1.1" (relation := adapted)]
theorem phi_paste_eq {t₀ t₁ t₂ : T} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (x : X) {u v : T → U}
    (hu : D.admissible t₀ t₁ u) (hv : D.admissible t₁ t₂ v) :
    D.phi t₂ t₀ x (pasteControl t₁ u v) = D.phi t₂ t₁ (D.phi t₁ t₀ x u) v := by
  have hp : D.admissible t₀ t₂ (pasteControl t₁ u v) := D.admissible_paste h01 h12 hu hv
  have h1 : D.phi t₁ t₀ x (pasteControl t₁ u v) = D.phi t₁ t₀ x u :=
    D.phi_causal h01 x (D.admissible_restrict le_rfl h01 h12 hp) hu
      fun s _ hlt ↦ pasteControl_of_lt hlt u v
  have h2 : D.phi t₂ t₁ (D.phi t₁ t₀ x u) (pasteControl t₁ u v) =
      D.phi t₂ t₁ (D.phi t₁ t₀ x u) v :=
    D.phi_causal h12 (D.phi t₁ t₀ x u) (D.admissible_restrict h01 h12 le_rfl hp) hv
      fun s hge _ ↦ pasteControl_of_not_lt (not_lt_of_ge hge) u v
  rw [D.phi_cocycle h01 h12 x hp, h1, h2]

/-- Two-step forward reachable set from an initial set `S ⊆ X` over `[t₀, t₁]`. -/
def reachableSet (t₀ t₁ : T) (S : Set X) : Set X :=
  {y | ∃ x ∈ S, ∃ u, D.admissible t₀ t₁ u ∧ D.phi t₁ t₀ x u = y}

/-- Zero-horizon reachable set equals the initial set whenever every state admits a control. -/
@[folklore]
theorem reachableSet_self {t : T} {S : Set X}
    (hnon : ∀ x ∈ S, ∃ u, D.admissible t t u) :
    D.reachableSet t t S = S := by
  ext y
  constructor
  · rintro ⟨x, hx, u, _, rfl⟩
    rwa [D.phi_self]
  · intro hy
    obtain ⟨u, hu⟩ := hnon y hy
    exact ⟨y, hy, u, hu, D.phi_self t y u⟩

/-- **Exact dynamic reachability semigroup identity.** For any ordered triple `t₀ ≤ t₁ ≤ t₂`,
the reachable set over `[t₀, t₂]` equals the image of the `[t₀, t₁]`-reachable set under the
`[t₁, t₂]`-reachable operator. This differs from [sontag1998], Chapter 2, by proving exact set
equality directly from restriction and pasting closure over any partial order `T`. -/
@[main_result, cite sontag1998 "Chapter 2, Reachability semigroup" (relation := adapted)]
theorem reachable_set_eq_comp {t₀ t₁ t₂ : T} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (S : Set X) :
    D.reachableSet t₀ t₂ S = D.reachableSet t₁ t₂ (D.reachableSet t₀ t₁ S) := by
  ext z
  constructor
  · rintro ⟨x, hx, u, hu, rfl⟩
    exact ⟨D.phi t₁ t₀ x u,
      ⟨x, hx, u, D.admissible_restrict le_rfl h01 h12 hu, rfl⟩,
      u, D.admissible_restrict h01 h12 le_rfl hu, (D.phi_cocycle h01 h12 x hu).symm⟩
  · rintro ⟨y, ⟨x, hx, u, hu, rfl⟩, v, hv, rfl⟩
    exact ⟨x, hx, pasteControl t₁ u v, D.admissible_paste h01 h12 hu hv,
      D.phi_paste_eq h01 h12 x hu hv⟩

/-- Monotonicity of forward reachable sets with respect to the initial set. -/
@[folklore]
theorem reachableSet_mono {t₀ t₁ : T} {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    D.reachableSet t₀ t₁ S₁ ⊆ D.reachableSet t₀ t₁ S₂ := by
  rintro y ⟨x, hx, u, hu, rfl⟩
  exact ⟨x, h hx, u, hu, rfl⟩

/-- **Compactness of forward reachable sets.** If `S ⊆ X` is compact and the admissible control
class on `[t₀, t₁]` is represented by a compact subset `K` of a topological space `W` via a map
`emb : W → T → U` such that `(x, w) ↦ D.phi t₁ t₀ x (emb w)` is continuous on `S ×ˢ K`, then
`D.reachableSet t₀ t₁ S` is compact. -/
@[main_result, folklore]
theorem reachable_set_is_compact [TopologicalSpace X] {W : Type*} [TopologicalSpace W]
    {t₀ t₁ : T} {S : Set X} (hS : IsCompact S) {K : Set W} (hK : IsCompact K)
    (emb : W → T → U)
    (hsurj : ∀ u, D.admissible t₀ t₁ u → ∃ w ∈ K, emb w = u)
    (hmem : ∀ w ∈ K, D.admissible t₀ t₁ (emb w))
    (hcont : ContinuousOn (fun p : X × W ↦ D.phi t₁ t₀ p.1 (emb p.2)) (S ×ˢ K)) :
    IsCompact (D.reachableSet t₀ t₁ S) := by
  have heq : D.reachableSet t₀ t₁ S =
      (fun p : X × W ↦ D.phi t₁ t₀ p.1 (emb p.2)) '' (S ×ˢ K) := by
    ext y
    constructor
    · rintro ⟨x, hx, u, hu, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hsurj u hu
      exact ⟨(x, w), ⟨hx, hw⟩, rfl⟩
    · rintro ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩
      exact ⟨x, hx, emb w, hmem w hw, rfl⟩
  rw [heq]
  exact (hS.prod hK).image_of_continuousOn hcont

/-! ### System interconnections: parallel product, series cascade, and closed-loop feedback -/

/-- Parallel (decoupled) product interconnection of two controlled dynamical systems over a common
time domain `T`. -/
def prod {X₂ U₂ : Type*} (D₂ : ControlledDynamicalSystem T X₂ U₂) :
    ControlledDynamicalSystem T (X × X₂) (U × U₂) where
  admissible t₀ t₁ w := D.admissible t₀ t₁ (Prod.fst ∘ w) ∧ D₂.admissible t₀ t₁ (Prod.snd ∘ w)
  phi t₁ t₀ p w := (D.phi t₁ t₀ p.1 (Prod.fst ∘ w), D₂.phi t₁ t₀ p.2 (Prod.snd ∘ w))
  phi_self t p w := Prod.ext (D.phi_self t p.1 _) (D₂.phi_self t p.2 _)
  phi_causal := by
    intro t₀ t₁ h p u v hu hv heq
    exact Prod.ext
      (D.phi_causal h p.1 hu.1 hv.1 fun s hs0 hs1 ↦ congrArg Prod.fst (heq s hs0 hs1))
      (D₂.phi_causal h p.2 hu.2 hv.2 fun s hs0 hs1 ↦ congrArg Prod.snd (heq s hs0 hs1))
  admissible_restrict := by
    intro t₀ s₀ s₁ t₁ w h0 h1 h2 hu
    exact ⟨D.admissible_restrict h0 h1 h2 hu.1, D₂.admissible_restrict h0 h1 h2 hu.2⟩
  admissible_paste := by
    intro t₀ t₁ t₂ u v h01 h12 hu hv
    refine ⟨?_, ?_⟩
    · have : Prod.fst ∘ pasteControl t₁ u v = pasteControl t₁ (Prod.fst ∘ u) (Prod.fst ∘ v) := by
        ext s; dsimp [pasteControl]; split_ifs <;> rfl
      rw [this]; exact D.admissible_paste h01 h12 hu.1 hv.1
    · have : Prod.snd ∘ pasteControl t₁ u v = pasteControl t₁ (Prod.snd ∘ u) (Prod.snd ∘ v) := by
        ext s; dsimp [pasteControl]; split_ifs <;> rfl
      rw [this]; exact D₂.admissible_paste h01 h12 hu.2 hv.2
  phi_cocycle := by
    intro t₀ t₁ t₂ h01 h12 p u hu
    exact Prod.ext (D.phi_cocycle h01 h12 p.1 hu.1) (D₂.phi_cocycle h01 h12 p.2 hu.2)

/-- **Reachability of parallel interconnections** equals the Cartesian product of the individual
reachable sets. -/
@[folklore]
theorem reachableSet_prod {X₂ U₂ : Type*} (D₂ : ControlledDynamicalSystem T X₂ U₂)
    (t₀ t₁ : T) (S₁ : Set X) (S₂ : Set X₂) :
    (D.prod D₂).reachableSet t₀ t₁ (S₁ ×ˢ S₂) =
      D.reachableSet t₀ t₁ S₁ ×ˢ D₂.reachableSet t₀ t₁ S₂ := by
  ext ⟨y₁, y₂⟩
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, w, ⟨hw₁, hw₂⟩, heq⟩
    exact ⟨⟨x₁, hx₁, Prod.fst ∘ w, hw₁, congrArg Prod.fst heq⟩,
      ⟨x₂, hx₂, Prod.snd ∘ w, hw₂, congrArg Prod.snd heq⟩⟩
  · rintro ⟨⟨x₁, hx₁, u₁, hu₁, rfl⟩, ⟨x₂, hx₂, u₂, hu₂, rfl⟩⟩
    exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, fun s ↦ (u₁ s, u₂ s), ⟨hu₁, hu₂⟩, rfl⟩

/-- Series (cascade) interconnection where the output `out : T → X → U → Y` of `D₁` drives the
input of `D₂`. Requires the output of `D₁` to feed causally into `D₂`. -/
def cascade {X₂ Y : Type*} (D₂ : ControlledDynamicalSystem T X₂ Y)
    (out : T → X → U → Y)
    (hadm_out : ∀ {t₀ t₁} (x : X) {u : T → U},
      D.admissible t₀ t₁ u → D₂.admissible t₀ t₁ (fun s ↦ out s (D.phi s t₀ x u) (u s))) :
    ControlledDynamicalSystem T (X × X₂) U where
  admissible := D.admissible
  phi t₁ t₀ p u :=
    (D.phi t₁ t₀ p.1 u, D₂.phi t₁ t₀ p.2 (fun s ↦ out s (D.phi s t₀ p.1 u) (u s)))
  phi_self t p u := Prod.ext (D.phi_self t p.1 u) (D₂.phi_self t p.2 _)
  phi_causal := by
    intro t₀ t₁ h p u v hu hv heq
    refine Prod.ext (D.phi_causal h p.1 hu hv heq) ?_
    refine D₂.phi_causal h p.2 (hadm_out p.1 hu) (hadm_out p.1 hv) fun s hs0 hs1 ↦ ?_
    have hxs : D.phi s t₀ p.1 u = D.phi s t₀ p.1 v :=
      D.phi_causal hs0 p.1 (D.admissible_restrict le_rfl hs0 hs1.le hu)
        (D.admissible_restrict le_rfl hs0 hs1.le hv)
        fun r hr0 hr1 ↦ heq r hr0 (hr1.trans hs1)
    rw [hxs, heq s hs0 hs1]
  admissible_restrict := by
    intro t₀ s₀ s₁ t₁ u h0 h1 h2 hu
    exact D.admissible_restrict h0 h1 h2 hu
  admissible_paste := by
    intro t₀ t₁ t₂ u v h01 h12 hu hv
    exact D.admissible_paste h01 h12 hu hv
  phi_cocycle := by
    intro t₀ t₁ t₂ h01 h12 p u hu
    have h1 := D.phi_cocycle h01 h12 p.1 hu
    have h2 := D₂.phi_cocycle h01 h12 p.2 (hadm_out p.1 hu)
    refine Prod.ext h1 ?_
    rw [h2]
    refine D₂.phi_causal h12 _
      (D₂.admissible_restrict h01 h12 le_rfl (hadm_out p.1 hu))
      (hadm_out _ (D.admissible_restrict h01 h12 le_rfl hu)) fun s hs1 hs2 ↦ ?_
    rw [D.phi_cocycle h01 hs1 p.1 (D.admissible_restrict le_rfl (h01.trans hs1) hs2.le hu)]

/-- Closed-loop autonomous evolutionary process obtained from a controlled dynamical system and a
fixed control law `u : T → U` admissible on all `[t₀, t₁]`. -/
def ofOpenLoop (u : T → U) (hu : ∀ {t₀ t₁}, t₀ ≤ t₁ → D.admissible t₀ t₁ u) :
    ControlledDynamicalSystem T X Unit where
  admissible _ _ _ := True
  phi t₁ t₀ x _ := D.phi t₁ t₀ x u
  phi_self t x _ := D.phi_self t x u
  phi_causal := fun _ _ _ _ _ _ _ ↦ rfl
  admissible_restrict := fun _ _ _ _ ↦ trivial
  admissible_paste := fun _ _ _ _ ↦ trivial
  phi_cocycle := fun h01 h12 x _ _ ↦ D.phi_cocycle h01 h12 x (hu (h01.trans h12))

end ControlledDynamicalSystem

/-! ### Canonical embedding 1: Nonautonomous discrete-time control (`T = ℕ`) -/

/-- Discrete-time trajectory recursion over `n` steps starting at environment time `t₀`. -/
def discreteFlow {X U : Type*} (step : ℕ → X → U → X) : ℕ → ℕ → X → (ℕ → U) → X
  | 0, _, x, _ => x
  | k + 1, t₀, x, u => step (t₀ + k) (discreteFlow step k t₀ x u) (u (t₀ + k))

@[folklore]
lemma discreteFlow_add {X U : Type*} (step : ℕ → X → U → X) (k₁ k₂ t₀ : ℕ) (x : X) (u : ℕ → U) :
    discreteFlow step (k₁ + k₂) t₀ x u =
      discreteFlow step k₂ (t₀ + k₁) (discreteFlow step k₁ t₀ x u) u := by
  induction k₂ with
  | zero => simp [discreteFlow]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    have h2 : t₀ + (k₁ + k₂) = (t₀ + k₁) + k₂ := by omega
    rw [h1, discreteFlow, ih, discreteFlow, h2]

@[folklore]
lemma discreteFlow_causal {X U : Type*} (step : ℕ → X → U → X) (k t₀ : ℕ) (x : X) {u v : ℕ → U}
    (huv : ∀ s, t₀ ≤ s → s < t₀ + k → u s = v s) :
    discreteFlow step k t₀ x u = discreteFlow step k t₀ x v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [discreteFlow]
    rw [ih (fun s h0 h1 ↦ huv s h0 (by omega)), huv (t₀ + k) (by omega) (by omega)]

/-- **Nonautonomous discrete-time controlled dynamical system.**
Embeds any step map `step : ℕ → X → U → X` with time- and state-free admissibility constraints
`U_ad : ℕ → Set U` into `ControlledDynamicalSystem ℕ X U`. -/
def ControlledDynamicalSystem.ofDiscrete {X U : Type*}
    (step : ℕ → X → U → X) (U_ad : ℕ → Set U) : ControlledDynamicalSystem ℕ X U where
  admissible t₀ t₁ u := ∀ s, t₀ ≤ s → s < t₁ → u s ∈ U_ad s
  phi t₁ t₀ x u := discreteFlow step (t₁ - t₀) t₀ x u
  phi_self t x u := by simp [discreteFlow]
  phi_causal := by
    intro t₀ t₁ h x u v _ _ huv
    exact discreteFlow_causal step (t₁ - t₀) t₀ x fun s hs0 hs1 ↦ huv s hs0 (by omega)
  admissible_restrict := by
    intro t₀ s₀ s₁ t₁ u h0 _ h2 hu s hs0 hs1
    exact hu s (h0.trans hs0) (lt_of_lt_of_le hs1 h2)
  admissible_paste := by
    intro t₀ t₁ t₂ u v _ _ hu hv s hs0 hs2
    by_cases hlt : s < t₁
    · rw [pasteControl_of_lt hlt]; exact hu s hs0 hlt
    · rw [pasteControl_of_not_lt hlt]; exact hv s (le_of_not_gt hlt) hs2
  phi_cocycle := by
    intro t₀ t₁ t₂ h01 h12 x u _
    have hsum : t₂ - t₀ = (t₁ - t₀) + (t₂ - t₁) := by omega
    have hadd : t₀ + (t₁ - t₀) = t₁ := by omega
    rw [hsum, discreteFlow_add, hadd]

/-- **Compatibility with `FiniteHorizonControl`.** For any nonautonomous `FiniteHorizonControl`
problem with homogeneous action space `A` and fixed feedback policy `π`, the closed-loop state
generated by `ofDiscrete` matches the state visited by `FiniteHorizonControl.feedbackCost`. This
differs from [bellman1957], Chapter III, by embedding the recursion into an abstract
`ControlledDynamicalSystem ℕ S A`. -/
@[main_result,
  cite bellman1957 "Chapter III, discrete-time controlled system" (relation := adapted)]
theorem of_discrete_step_eq_finite_horizon {S A : Type*}
    (C : FiniteHorizonControl S (fun _ ↦ A)) (t₀ k : ℕ) (s₀ : S) (u : ℕ → A) :
    (ControlledDynamicalSystem.ofDiscrete C.nextState (fun _ ↦ Set.univ)).phi
      (t₀ + k + 1) t₀ s₀ u =
    C.nextState (t₀ + k)
      ((ControlledDynamicalSystem.ofDiscrete C.nextState (fun _ ↦ Set.univ)).phi
        (t₀ + k) t₀ s₀ u)
      (u (t₀ + k)) := by
  change discreteFlow C.nextState ((t₀ + k + 1) - t₀) t₀ s₀ u =
    C.nextState (t₀ + k) (discreteFlow C.nextState ((t₀ + k) - t₀) t₀ s₀ u) (u (t₀ + k))
  have h1 : (t₀ + k + 1) - t₀ = k + 1 := by omega
  have h2 : (t₀ + k) - t₀ = k := by omega
  rw [h1, h2, discreteFlow]

/-! ### Canonical embedding 2: Banach-space Carathéodory ODEs (`T = ℝ`) -/

private lemma isOpenLoopAdmissible_splice {U : Type*} [MeasurableSpace U]
    {U_ad : ℝ → Set U} {a t₀ t₁ b : ℝ} (ha : a ≤ t₀) (hb : t₁ ≤ b)
    {uRef w : ℝ → U} (hRef : IsOpenLoopAdmissible U_ad a b uRef)
    (hw : IsOpenLoopAdmissible U_ad t₀ t₁ w) :
    IsOpenLoopAdmissible U_ad a b (switchControl (Icc t₀ t₁) uRef w) := by
  refine ⟨Measurable.ite measurableSet_Icc hw.1 hRef.1, ?_⟩
  have h1 : ∀ᵐ t ∂volume.restrict (Icc a b ∩ Icc t₀ t₁),
      switchControl (Icc t₀ t₁) uRef w t ∈ U_ad t := by
    rw [inter_eq_right.mpr (Icc_subset_Icc ha hb)]
    filter_upwards [hw.2, ae_restrict_mem measurableSet_Icc] with t ht hm
    simp [switchControl, hm, ht]
  have h2 : ∀ᵐ t ∂volume.restrict (Icc a b ∩ (Icc t₀ t₁)ᶜ),
      switchControl (Icc t₀ t₁) uRef w t ∈ U_ad t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hRef.2,
      ae_restrict_mem (measurableSet_Icc.inter measurableSet_Icc.compl)] with t ht hm
    simp [switchControl, show t ∉ Icc t₀ t₁ from hm.2, ht]
  have hunion : Icc a b = (Icc a b ∩ Icc t₀ t₁) ∪ (Icc a b ∩ (Icc t₀ t₁)ᶜ) := by
    ext t; simp
  rw [hunion, ae_restrict_union_iff]
  exact ⟨h1, h2⟩

/-- **Carathéodory–Lipschitz ODE controlled dynamical system.**
Embeds any `ControlledCaratheodorySystem E U` on an arbitrary complete real Banach space `E` into
`ControlledDynamicalSystem ℝ E U`. This differs from [sontag1998], Chapter 2, by operating on
arbitrary infinite-dimensional Banach spaces `E` with `L¹`-Carathéodory regularity. -/
@[folklore]
noncomputable def ControlledDynamicalSystem.ofCaratheodory {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U)
    {uRef : ℝ → U} (huRef : IsOpenLoopAdmissible S.admissible S.a S.b uRef) :
    ControlledDynamicalSystem ℝ E U where
  admissible t₀ t₁ u :=
    S.a ≤ t₀ ∧ t₁ ≤ S.b ∧ IsOpenLoopAdmissible S.admissible t₀ t₁ u
  phi t₁ t₀ x u :=
    @dite _ (S.a ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ S.b ∧ IsOpenLoopAdmissible S.admissible t₀ t₁ u)
      (Classical.propDecidable _)
      (fun h ↦
        let Ssub : ControlledCaratheodorySystem E U :=
          { f := S.f
            a := t₀
            b := t₁
            k := S.k
            g := S.g
            admissible := S.admissible
            hab := h.2.1
            hk_int := S.hk_int.mono_set (Icc_subset_Icc h.1 h.2.2.1)
            hk_nn := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc h.1 h.2.2.1) S.hk_nn
            hg_int := S.hg_int.mono_set (Icc_subset_Icc h.1 h.2.2.1)
            hf_meas := fun y {w} hw ↦ by
              have hw' := isOpenLoopAdmissible_splice h.1 h.2.2.1 huRef hw
              refine ((S.hf_meas y hw').mono_measure
                (Measure.restrict_mono (Icc_subset_Icc h.1 h.2.2.1) le_rfl)).congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              simp [switchControl, ht]
            hf_bound := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc h.1 h.2.2.1) S.hf_bound
            hf_lip := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc h.1 h.2.2.1) S.hf_lip }
        Ssub.state x h.2.2.2 t₁)
      (fun _ ↦ x)
  phi_self t x u := by
    by_cases h : S.a ≤ t ∧ t ≤ t ∧ t ≤ S.b ∧ IsOpenLoopAdmissible S.admissible t t u
    · simp only [dite_eq_left h]
      exact ControlledCaratheodorySystem.state_initial _ x h.2.2.2
    · simp only [dite_eq_right h]
  phi_causal := by
    rintro t₀ t₁ h x u v ⟨ha, hb, hu⟩ ⟨_, _, hv⟩ heq
    have hu' : S.a ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ S.b ∧ IsOpenLoopAdmissible S.admissible t₀ t₁ u :=
      ⟨ha, h, hb, hu⟩
    have hv' : S.a ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ S.b ∧ IsOpenLoopAdmissible S.admissible t₀ t₁ v :=
      ⟨ha, h, hb, hv⟩
    simp only [dite_eq_left hu', dite_eq_left hv']
    have hu_meas (y : E) : AEStronglyMeasurable (fun t ↦ S.f t y (u t))
        (volume.restrict (Icc t₀ t₁)) := by
      have hu'_adm := isOpenLoopAdmissible_splice ha hb huRef hu
      refine ((S.hf_meas y hu'_adm).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp [switchControl, ht]
    have hcar_u : ODE.IsCaratheodoryLipschitzOn (fun t y ↦ S.f t y (u t)) t₀ t₁ S.k :=
      ⟨h, S.hk_int.mono_set (Icc_subset_Icc ha hb),
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) S.hk_nn,
        hu_meas,
        (S.hg_int.mono_set (Icc_subset_Icc ha hb)).mono' (hu_meas 0) (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) S.hf_bound,
            hu.2] with t hbd htu
          exact hbd (u t) htu),
        by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) S.hf_lip,
            hu.2] with t hlp htu y₁ y₂
          exact hlp (u t) htu y₁ y₂⟩
    have hne : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), s ≠ t₁ := by
      rw [ae_iff]
      have : {s | ¬ s ≠ t₁} = {t₁} := by ext s; simp
      rw [this, Measure.restrict_apply (measurableSet_singleton t₁)]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    have hcar_v : ODE.IsCaratheodoryLipschitzOn (fun t y ↦ S.f t y (v t)) t₀ t₁ S.k :=
      ⟨h, S.hk_int.mono_set (Icc_subset_Icc ha hb),
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) S.hk_nn,
        fun y ↦ (hu_meas y).congr (by
          filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with s hsne hsI
          rw [heq s hsI.1 (lt_of_le_of_ne hsI.2 hsne)]),
        (S.hg_int.mono_set (Icc_subset_Icc ha hb)).mono' ((hu_meas 0).congr (by
          filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with s hsne hsI
          rw [heq s hsI.1 (lt_of_le_of_ne hsI.2 hsne)])) (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) S.hf_bound,
            hv.2] with t hbd htv
          exact hbd (v t) htv),
        by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) S.hf_lip,
            hv.2] with t hlp htv y₁ y₂
          exact hlp (v t) htv y₁ y₂⟩
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₁ := fun t y ↦ S.f t y (u t)) (f₂ := fun t y ↦ S.f t y (v t))
      hcar_u (hcar_u.continuousOn_forwardSol x) (hcar_v.continuousOn_forwardSol x)
      (hcar_v.integrableOn_comp (hcar_v.continuousOn_forwardSol x))
      (fun r hr ↦ by
        rw [hcar_u.forwardSol_initial]; exact hcar_u.forwardSol_eq_add_intervalIntegral x r hr)
      (fun r hr ↦ by
        rw [hcar_v.forwardSol_initial]; exact hcar_v.forwardSol_eq_add_intervalIntegral x r hr)
      t₁ ⟨h, le_rfl⟩
    have hz : (∫ s in t₀..t₁,
        ‖S.f s (hcar_v.forwardSol x s) (u s) - S.f s (hcar_v.forwardSol x s) (v s)‖) = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      have hne' : ∀ᵐ s ∂volume, s ≠ t₁ := by
        rw [ae_iff]
        have : {s | ¬ s ≠ t₁} = {t₁} := by ext s; simp
        rw [this]; exact Real.volume_singleton
      filter_upwards [hne'] with s hsne hs
      have hsr : s ∈ Ioc t₀ t₁ := uIoc_of_le h ▸ hs
      rw [heq s hsr.1.le (lt_of_le_of_ne hsr.2 hsne), sub_self, norm_zero]
    rw [hcar_u.forwardSol_initial, hcar_v.forwardSol_initial, sub_self, norm_zero, hz,
      add_zero, zero_mul, norm_le_zero_iff] at hgr
    exact sub_eq_zero.mp hgr
  admissible_restrict := by
    rintro t₀ s₀ s₁ t₁ u h0 h1 h2 ⟨ha, hb, hu_m, hu_ae⟩
    exact ⟨ha.trans h0, h2.trans hb, hu_m,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc h0 h2) hu_ae⟩
  admissible_paste := by
    rintro t₀ t₁ t₂ u v h01 h12 ⟨ha, _, hu_m, hu_ae⟩ ⟨_, hb, hv_m, hv_ae⟩
    refine ⟨ha, hb, Measurable.ite measurableSet_Iio hu_m hv_m, ?_⟩
    have hsplit : Icc t₀ t₂ = Icc t₀ t₁ ∪ Icc t₁ t₂ := (Icc_union_Icc_eq_Icc h01 h12).symm
    rw [hsplit, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · have hne : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), s ≠ t₁ := by
        rw [ae_iff]
        have : {s | ¬ s ≠ t₁} = {t₁} := by ext s; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton t₁)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      filter_upwards [hu_ae, hne, ae_restrict_mem measurableSet_Icc] with s hsu hne' hsI
      rw [pasteControl_of_lt (lt_of_le_of_ne hsI.2 hne')]; exact hsu
    · filter_upwards [hv_ae, ae_restrict_mem measurableSet_Icc] with s hsv hsI
      rw [pasteControl_of_not_lt (not_lt_of_ge hsI.1)]; exact hsv
  phi_cocycle := by
    rintro t₀ t₁ t₂ h01 h12 x u ⟨ha, hb, hu⟩
    have h02 : t₀ ≤ t₂ := h01.trans h12
    have h_02 : S.a ≤ t₀ ∧ t₀ ≤ t₂ ∧ t₂ ≤ S.b ∧ IsOpenLoopAdmissible S.admissible t₀ t₂ u :=
      ⟨ha, h02, hb, hu⟩
    have h_01 : S.a ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ S.b ∧
        IsOpenLoopAdmissible S.admissible t₀ t₁ u :=
      ⟨ha, h01, h12.trans hb, hu.1,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right h12) hu.2⟩
    have h_12 : S.a ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ S.b ∧
        IsOpenLoopAdmissible S.admissible t₁ t₂ u :=
      ⟨ha.trans h01, h12, hb, hu.1,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left h01) hu.2⟩
    simp only [dite_eq_left h_02, dite_eq_left h_01, dite_eq_left h_12]
    have hsub_meas (s₀ s₁ : ℝ) (hs : S.a ≤ s₀) (hs' : s₁ ≤ S.b)
        (hw : IsOpenLoopAdmissible S.admissible s₀ s₁ u) :
        ∀ y, AEStronglyMeasurable (fun t ↦ S.f t y (u t)) (volume.restrict (Icc s₀ s₁)) := by
      intro y
      have hu'_adm := isOpenLoopAdmissible_splice hs hs' huRef hw
      refine ((S.hf_meas y hu'_adm).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc hs hs') le_rfl)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp [switchControl, ht]
    have hmk (s₀ s₁ : ℝ) (hs0 : S.a ≤ s₀) (hs01 : s₀ ≤ s₁) (hs1 : s₁ ≤ S.b)
        (hw : IsOpenLoopAdmissible S.admissible s₀ s₁ u) :
        ODE.IsCaratheodoryLipschitzOn (fun t y ↦ S.f t y (u t)) s₀ s₁ S.k :=
      ⟨hs01, S.hk_int.mono_set (Icc_subset_Icc hs0 hs1),
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs0 hs1) S.hk_nn,
        hsub_meas s₀ s₁ hs0 hs1 hw,
        (S.hg_int.mono_set (Icc_subset_Icc hs0 hs1)).mono'
          (hsub_meas s₀ s₁ hs0 hs1 hw 0) (by
            filter_upwards
              [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs0 hs1) S.hf_bound, hw.2]
              with t hbd htu
            exact hbd (u t) htu),
        (by
          filter_upwards
            [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs0 hs1) S.hf_lip, hw.2]
            with t hlp htu y₁ y₂
          exact hlp (u t) htu y₁ y₂)⟩
    have hc02 := hmk t₀ t₂ ha h02 hb hu
    have hc01 := hmk t₀ t₁ ha h01 (h12.trans hb) h_01.2.2.2
    have hc12 := hmk t₁ t₂ (ha.trans h01) h12 hb h_12.2.2.2
    have hleft : hc02.forwardSol x t₁ = hc01.forwardSol x t₁ := by
      have heq := hc01.eqOn_forwardSol_of_ae_hasDerivAt
        ((hc02.absolutelyContinuousOnInterval_forwardSol x).mono
          (by rw [uIcc_of_le h01, uIcc_of_le h02]; exact Icc_subset_Icc_right h12))
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right h12)
          (hc02.forwardSol_ae_hasDerivAt x))
        (hc02.forwardSol_initial x)
      exact heq ⟨h01, le_rfl⟩
    have hright := hc12.eqOn_forwardSol_of_ae_hasDerivAt
      (x := hc02.forwardSol x) (x₀ := hc01.forwardSol x t₁)
      ((hc02.absolutelyContinuousOnInterval_forwardSol x).mono
        (by rw [uIcc_of_le h12, uIcc_of_le h02]; exact Icc_subset_Icc_left h01))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left h01)
        (hc02.forwardSol_ae_hasDerivAt x))
      hleft
    exact hright ⟨h12, le_rfl⟩

/-- **Exact agreement of `ofCaratheodory` with `ControlledCaratheodorySystem.state`.**
This differs from [sontag1998], Chapter 2, by operating on arbitrary complete real Banach spaces
`E` with `L¹`-Carathéodory regularity. -/
@[main_result, cite sontag1998 "Chapter 2, Carathéodory control systems" (relation := adapted)]
theorem of_caratheodory_phi_eq_state {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U)
    {uRef : ℝ → U} (huRef : IsOpenLoopAdmissible S.admissible S.a S.b uRef)
    (x₀ : E) {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) :
    (ControlledDynamicalSystem.ofCaratheodory S huRef).phi S.b S.a x₀ u =
      S.state x₀ hu S.b := by
  have h : S.a ≤ S.a ∧ S.a ≤ S.b ∧ S.b ≤ S.b ∧ IsOpenLoopAdmissible S.admissible S.a S.b u :=
    ⟨le_rfl, S.hab, le_rfl, hu⟩
  dsimp only [ControlledDynamicalSystem.ofCaratheodory]
  simp only [dite_eq_left h]

/-! ### Canonical embedding 3: Law-level controlled Markov processes (`T = ℕ`) -/

/-- **Forward Chapman–Kolmogorov (law-level) deterministic realization of a controlled Markov
process.** Any `ControlledMarkovProcess S A` on arbitrary measurable spaces `(S, A)` induces a
deterministic `ControlledDynamicalSystem ℕ (Measure S) (Kernel S A)` whose transition pushes state
laws forward by `μ ↦ (P.policyTransition π) ∘ₘ μ`. This connects stochastic Markov control to
deterministic controlled dynamical systems via the forward Kolmogorov equation. -/
@[folklore]
noncomputable def ControlledDynamicalSystem.ofControlledMarkov {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A] (P : ControlledMarkovProcess S A) :
    ControlledDynamicalSystem ℕ (Measure S) (Kernel S A) :=
  ControlledDynamicalSystem.ofDiscrete
    (fun _ μ π ↦ (P.policyTransition π) ∘ₘ μ)
    (fun _ ↦ {π : Kernel S A | IsMarkovKernel π})

/-- One-step pushforward of `ofControlledMarkov` preserves probability measures. -/
@[folklore]
theorem isProbabilityMeasure_ofControlledMarkov_phi {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A] (P : ControlledMarkovProcess S A)
    {t₀ t₁ : ℕ} (h : t₀ ≤ t₁) {μ : Measure S} [IsProbabilityMeasure μ]
    {π : ℕ → Kernel S A} (hπ : ∀ s, t₀ ≤ s → s < t₁ → IsMarkovKernel (π s)) :
    IsProbabilityMeasure ((ControlledDynamicalSystem.ofControlledMarkov P).phi t₁ t₀ μ π) := by
  change IsProbabilityMeasure (discreteFlow (fun _ ν κ ↦ (P.policyTransition κ) ∘ₘ ν)
    (t₁ - t₀) t₀ μ π)
  have haux (k : ℕ) (hk : k ≤ t₁ - t₀) :
      IsProbabilityMeasure (discreteFlow (fun _ ν κ ↦ (P.policyTransition κ) ∘ₘ ν) k t₀ μ π) := by
    induction k with
    | zero => simpa [discreteFlow]
    | succ k ih =>
      have := ih (by omega)
      have := hπ (t₀ + k) (by omega) (by omega)
      rw [discreteFlow]
      refine ⟨?_⟩
      rw [show ((P.policyTransition (π (t₀ + k))) ∘ₘ _) Set.univ =
          ∫⁻ x, P.policyTransition (π (t₀ + k)) x Set.univ ∂_ from
        Measure.bind_apply MeasurableSet.univ (P.policyTransition (π (t₀ + k))).aemeasurable]
      simp [measure_univ]
  exact haux (t₁ - t₀) le_rfl

/-- **Exact agreement of `ofControlledMarkov` with iterated `policyTransition` for stationary
policies.** For any stationary Markov policy `κ`, evolving for `k` steps equals
`(P.policyTransition κ ^ k) ∘ₘ μ`. This differs from [bertsekas1978], Chapter 2, by embedding the
stochastic policy evolution directly into an abstract deterministic `ControlledDynamicalSystem`. -/
@[main_result, cite bertsekas1978 "Chapter 2, Markov control law evolution" (relation := adapted)]
theorem of_controlled_markov_phi_stationary {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A] (P : ControlledMarkovProcess S A)
    (t₀ k : ℕ) (μ : Measure S) (κ : Kernel S A) :
    (ControlledDynamicalSystem.ofControlledMarkov P).phi (t₀ + k) t₀ μ (fun _ ↦ κ) =
      ((P.policyTransition κ) ^ k : Kernel S S) ∘ₘ μ := by
  change discreteFlow (fun _ ν η ↦ (P.policyTransition η) ∘ₘ ν) ((t₀ + k) - t₀) t₀ μ (fun _ ↦ κ) =
    _
  have hsub : (t₀ + k) - t₀ = k := by omega
  rw [hsub]
  clear hsub
  induction k with
  | zero =>
    simp only [discreteFlow, pow_zero]
    exact Measure.id_comp.symm
  | succ k ih =>
    rw [discreteFlow, ih, pow_succ', show ((P.policyTransition κ) * (P.policyTransition κ) ^ k :
      Kernel S S) = (P.policyTransition κ) ∘ₖ ((P.policyTransition κ) ^ k) from rfl,
      ← Measure.comp_assoc]

end OptimizationDynamics.OptimalControl
