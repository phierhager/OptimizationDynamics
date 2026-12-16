/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import OptimizationDynamics.Oracle.ApproxMin

/-!
# Bayesian games with subjective beliefs

In a *Bayesian game with subjective beliefs*, player `i` privately observes a signal (type)
`t ∈ S i`, holds a conditional belief `belief i t` — a probability measure on signal profiles —
and chooses an action in `A i`. A (pure, measurable) strategy maps signals to actions, and the
*interim loss* of player `i` of type `t` is its expected loss under its own belief, with its own
signal set to `t`. No common prior is assumed: the belief kernels of different players need not
be conditionals of one joint distribution.

A strategy profile is an (`ε`-)*Bayes–Nash equilibrium* if its interim losses are integrable
(`IsInterimIntegrable`) and no type of any player can lower its interim loss (by more than `ε`)
by switching to another measurable strategy. Since the interim loss of type `t` depends on the
deviating strategy only through its action at `t`, this is equivalent to every type playing an
(`ε`-)best response at the action level. *Ex-post*
equilibria, in which every action is a best response for every realized signal profile, are
Bayes–Nash equilibria for every system of beliefs.

## Main definitions

* `SubjectiveBayesianGame ι S A`: losses and Markov belief kernels.
* `SubjectiveBayesianGame.interimLoss`, `SubjectiveBayesianGame.actionInterimLoss`,
  `SubjectiveBayesianGame.IsInterimIntegrable`.
* `SubjectiveBayesianGame.IsApproxBayesNashEquilibrium`,
  `SubjectiveBayesianGame.IsBayesNashEquilibrium`.
* `SubjectiveBayesianGame.IsExPostEquilibrium`.

## Main results

* `SubjectiveBayesianGame.isApproxBayesNashEquilibrium_iff`: `ε`-Bayes–Nash equilibrium is
  pointwise `ε`-best response of every type.
* `SubjectiveBayesianGame.isBayesNashEquilibrium_iff`: the exact version.
* `SubjectiveBayesianGame.IsExPostEquilibrium.isBayesNashEquilibrium`: ex-post equilibria are
  Bayes–Nash equilibria.

## Implementation notes

The belief of player `i` is a kernel from its signals to *full* signal profiles; the own coordinate
of a sampled profile is overwritten by the true signal, so beliefs about the opponents' signals are
the only relevant part. Players minimize losses; utilities `u` enter as losses `-u`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace OptimizationDynamics

/-- A *Bayesian game with subjective beliefs*: player `i` with signal `t ∈ S i` holds the belief
`belief i t` on signal profiles and minimizes `loss i s a` at signal profile `s` and action
profile `a`. -/
structure SubjectiveBayesianGame (ι : Type*) (S A : ι → Type*) [∀ i, MeasurableSpace (S i)] where
  /-- The loss of each player at a signal profile and an action profile. -/
  loss : ι → (∀ j, S j) → (∀ j, A j) → ℝ
  /-- The conditional belief of each player about the signal profile, given its own signal. -/
  belief : ∀ i, Kernel (S i) (∀ j, S j)
  /-- Beliefs are probability measures. -/
  isMarkovKernel_belief : ∀ i, IsMarkovKernel (belief i)

namespace SubjectiveBayesianGame

variable {ι : Type*} [DecidableEq ι] {S A : ι → Type*} [∀ i, MeasurableSpace (S i)]
  (G : SubjectiveBayesianGame ι S A)

/-- The action profile played at the signal profile `s` under the strategy profile `σ`. -/
def play (σ : ∀ i, S i → A i) (s : ∀ i, S i) : ∀ i, A i := fun i ↦ σ i (s i)

/-- The *interim loss* of player `i` of type `t` under the strategy profile `σ`:
`∫ loss i s' (play σ s') d(belief i t)(s)` with `s' = update s i t`. -/
noncomputable def interimLoss (σ : ∀ i, S i → A i) (i : ι) (t : S i) : ℝ :=
  ∫ s, G.loss i (Function.update s i t) (play σ (Function.update s i t)) ∂G.belief i t

/-- The interim loss of player `i` of type `t` when it plays the action `b` while the others
follow `σ`. -/
noncomputable def actionInterimLoss (σ : ∀ i, S i → A i) (i : ι) (t : S i) (b : A i) : ℝ :=
  ∫ s, G.loss i (Function.update s i t)
    (Function.update (play σ (Function.update s i t)) i b) ∂G.belief i t

/-- The interim losses of `σ` are *integrable*: for every player `i`, type `t` and action `b`, the
loss of playing `b` against `σ` is integrable under the belief of type `t`. Without this, the
Bochner integrals defining the interim losses take the junk value `0`. -/
def IsInterimIntegrable (σ : ∀ i, S i → A i) : Prop :=
  ∀ i t (b : A i), Integrable (fun s ↦ G.loss i (Function.update s i t)
    (Function.update (play σ (Function.update s i t)) i b)) (G.belief i t)

variable [∀ i, MeasurableSpace (A i)]

/-- `σ` is an *`ε`-Bayes–Nash equilibrium*: a profile of measurable strategies with integrable
interim losses such that no type of any player lowers its interim loss by more than `ε` by
switching to another measurable strategy. -/
def IsApproxBayesNashEquilibrium (ε : ℝ) (σ : ∀ i, S i → A i) : Prop :=
  (∀ i, Measurable (σ i)) ∧ G.IsInterimIntegrable σ ∧
    ∀ i (τ : S i → A i), Measurable τ → ∀ t,
      G.interimLoss σ i t ≤ G.interimLoss (Function.update σ i τ) i t + ε

/-- `σ` is a *Bayes–Nash equilibrium*: a profile of measurable strategies with integrable interim
losses such that no type of any player lowers its interim loss by switching to another measurable
strategy. -/
def IsBayesNashEquilibrium (σ : ∀ i, S i → A i) : Prop :=
  (∀ i, Measurable (σ i)) ∧ G.IsInterimIntegrable σ ∧
    ∀ i (τ : S i → A i), Measurable τ → ∀ t,
      G.interimLoss σ i t ≤ G.interimLoss (Function.update σ i τ) i t

variable {G} {σ : ∀ i, S i → A i} {ε ε' : ℝ}

theorem isApproxBayesNashEquilibrium_zero_iff :
    G.IsApproxBayesNashEquilibrium 0 σ ↔ G.IsBayesNashEquilibrium σ := by
  simp [IsApproxBayesNashEquilibrium, IsBayesNashEquilibrium]

theorem IsApproxBayesNashEquilibrium.mono (h : G.IsApproxBayesNashEquilibrium ε σ)
    (hε : ε ≤ ε') : G.IsApproxBayesNashEquilibrium ε' σ :=
  ⟨h.1, h.2.1, fun i τ hτ t ↦ (h.2.2 i τ hτ t).trans (by linarith)⟩

omit [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)] in
/-- The play of a profile in which player `i` deviates to `τ`, at a profile whose `i`-th signal is
`t`, is the original play with player `i`'s action replaced by `τ t`. -/
theorem play_update (σ : ∀ i, S i → A i) (i : ι) (τ : S i → A i) (s : ∀ j, S j) (t : S i) :
    play (Function.update σ i τ) (Function.update s i t) =
      Function.update (play σ (Function.update s i t)) i (τ t) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [play]
  · simp [play, h]

omit [∀ i, MeasurableSpace (A i)] in
/-- The interim loss after a deviation to `τ` depends on `τ` only through its action at the own
type. -/
theorem interimLoss_update (σ : ∀ i, S i → A i) (i : ι) (τ : S i → A i) (t : S i) :
    G.interimLoss (Function.update σ i τ) i t = G.actionInterimLoss σ i t (τ t) := by
  simp only [interimLoss, actionInterimLoss, play_update]

omit [∀ i, MeasurableSpace (A i)] in
/-- Playing the equilibrium action gives the interim loss. -/
theorem actionInterimLoss_self (σ : ∀ i, S i → A i) (i : ι) (t : S i) :
    G.actionInterimLoss σ i t (σ i t) = G.interimLoss σ i t := by
  have := G.interimLoss_update σ i (σ i) t
  rw [Function.update_eq_self] at this
  exact this.symm

/-- **Bayes–Nash equilibrium is pointwise best response.** A profile of measurable strategies with
integrable interim losses is an `ε`-Bayes–Nash equilibrium if and only if every type of every
player plays an `ε`-best response against the others' strategies, at the level of actions. -/
@[main_result, folklore]
theorem isApproxBayesNashEquilibrium_iff :
    G.IsApproxBayesNashEquilibrium ε σ ↔ (∀ i, Measurable (σ i)) ∧ G.IsInterimIntegrable σ ∧
      ∀ i t, IsApproxMinOn ε (G.actionInterimLoss σ i t) Set.univ (σ i t) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i t b _ ↦ ?_, fun h i τ _ t ↦ ?_⟩
  · have := h i (fun _ ↦ b) measurable_const t
    rwa [interimLoss_update, ← actionInterimLoss_self] at this
  · rw [interimLoss_update, ← actionInterimLoss_self]
    exact h i t (τ t) (Set.mem_univ _)

/-- **Exact version.** A profile of measurable strategies is a Bayes–Nash equilibrium if and only
if every type of every player plays a best response at the level of actions. -/
theorem isBayesNashEquilibrium_iff :
    G.IsBayesNashEquilibrium σ ↔ (∀ i, Measurable (σ i)) ∧ G.IsInterimIntegrable σ ∧
      ∀ i t, IsMinOn (G.actionInterimLoss σ i t) Set.univ (σ i t) := by
  rw [← isApproxBayesNashEquilibrium_zero_iff, isApproxBayesNashEquilibrium_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i t ↦ ?_
  rw [isApproxMinOn_zero_iff]
  exact ⟨fun h b hb ↦ h b hb, fun h b hb ↦ h hb⟩

omit [∀ i, MeasurableSpace (A i)] in
/-- `σ` is an *ex-post equilibrium*: at every signal profile, every player's action is a best
response to the others' actions. -/
def IsExPostEquilibrium (G : SubjectiveBayesianGame ι S A) (σ : ∀ i, S i → A i) : Prop :=
  ∀ s i (b : A i), G.loss i s (play σ s) ≤ G.loss i s (Function.update (play σ s) i b)

/-- **Ex-post equilibria are Bayes–Nash equilibria** for every system of beliefs, provided the
relevant losses are integrable. -/
theorem IsExPostEquilibrium.isBayesNashEquilibrium (h : G.IsExPostEquilibrium σ)
    (hσ : ∀ i, Measurable (σ i)) (hint : G.IsInterimIntegrable σ) :
    G.IsBayesNashEquilibrium σ := by
  rw [isBayesNashEquilibrium_iff]
  refine ⟨hσ, hint, fun i t b _ ↦ ?_⟩
  change G.actionInterimLoss σ i t (σ i t) ≤ G.actionInterimLoss σ i t b
  refine integral_mono (hint i t (σ i t)) (hint i t b) fun s ↦ ?_
  have hplay : play σ (Function.update s i t) i = σ i t := by simp [play]
  simp only
  rw [← hplay, Function.update_eq_self]
  exact h _ i b

end SubjectiveBayesianGame

end OptimizationDynamics
