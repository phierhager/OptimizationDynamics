/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Bayesian.Subjective
public import Mathlib.Probability.Kernel.CondDistrib
import OptimizationDynamics.Meta.Provenance

/-!
# Common priors and almost-everywhere Bayes–Nash equilibria

A system of beliefs `κ i : Kernel (S i) (∀ j, S j)` of a Bayesian game is *consistent with the
common prior* `μ` on signal profiles ([harsanyi1968c]) if, for every player `i`, drawing the own
signal from its marginal `μ.map (eval i)` and then the profile from `κ i` reproduces the joint law
of the own signal and the profile under `μ`:

`μ.map (fun s ↦ (s i, s)) = μ.map (eval i) ⊗ₘ κ i`.

On standard Borel signal spaces, the regular conditional distribution
`commonPriorBelief μ i = condDistrib id (eval i) μ` is consistent, and a Markov kernel is
consistent if and only if it agrees with it almost everywhere under the marginal of the own
signal. Consistent beliefs reconstruct the prior and are concentrated on the own signal.

Conditional distributions are unique only almost everywhere, so the Bayes–Nash condition is
naturally imposed for almost every type: `σ` is an *almost-everywhere Bayes–Nash equilibrium* with
respect to type measures `m i` if, for every player and every measurable deviation, the interim
loss of almost every type does not decrease (the null set may depend on the deviation). This notion
is invariant under changes of the beliefs on null sets of types; in particular all belief systems
consistent with the same common prior have the same almost-everywhere Bayes–Nash equilibria.

## Main definitions

* `IsConsistentWithPrior μ κ`: beliefs consistent with the common prior `μ`.
* `commonPriorBelief μ i`: the regular conditional distribution of the profile given `s i`.
* `SubjectiveBayesianGame.ofCommonPrior loss μ`: the Bayesian game with common prior `μ`.
* `SubjectiveBayesianGame.IsAEInterimIntegrable`, `SubjectiveBayesianGame.IsAEBayesNashEquilibrium`.

## Main results

* `isConsistentWithPrior_commonPriorBelief`: the conditional distributions are consistent.
* `commonPriorConsistency_iff_almostEverywhereConditionalAgreement`: consistency is
  almost-everywhere equality with the conditional distributions.
* `IsConsistentWithPrior.bind_eq`, `IsConsistentWithPrior.ae_ae_apply_eq`: consistent beliefs
  reconstruct the prior and are concentrated on the own signal.
* `SubjectiveBayesianGame.IsBayesNashEquilibrium.isAEBayesNashEquilibrium`.
* `SubjectiveBayesianGame.isAEBayesNashEquilibrium_of_ae_isMinOn`: almost-everywhere best responses
  at the action level give an almost-everywhere Bayes–Nash equilibrium.
* `SubjectiveBayesianGame.IsExPostEquilibrium.isAEBayesNashEquilibrium`: ex-post equilibria with
  almost everywhere integrable interim losses are almost-everywhere Bayes–Nash equilibria.
* `IsConsistentWithPrior.ae_integrable_comp_update`: integrability under the prior transfers to
  almost every consistent belief.
* `SubjectiveBayesianGame.isAEBayesNashEquilibrium_congr_belief`: invariance under changes of the
  beliefs on null sets of types.
* `SubjectiveBayesianGame.isAEBayesNashEquilibrium_iff_of_isConsistentWithPrior`: all belief
  systems consistent with a common prior have the same almost-everywhere Bayes–Nash equilibria.

## Implementation notes

Beliefs are kernels to *full* signal profiles, as in `SubjectiveBayesianGame`; consistency pins
down the own coordinate almost surely (`IsConsistentWithPrior.ae_ae_apply_eq`), so this is
equivalent to the formulation with kernels to the opponents' signals.

## References

* [harsanyi1968c]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace OptimizationDynamics

variable {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]

/-! ### Beliefs consistent with a common prior -/

/-- The beliefs `κ i` are *consistent with the common prior* `μ`: for every player `i`, the
marginal of `s i` composed with `κ i` is the joint law of `(s i, s)` under `μ`.

The notion is meant for finite priors and Markov (or s-finite) kernels, as in all results below:
mathlib's `⊗ₘ` is `0` for kernels that are not s-finite, so for instance every such system of
kernels is consistent with the zero measure. -/
def IsConsistentWithPrior (μ : Measure (∀ j, S j)) (κ : ∀ i, Kernel (S i) (∀ j, S j)) : Prop :=
  ∀ i, μ.map (fun s ↦ (s i, s)) = μ.map (Function.eval i) ⊗ₘ κ i

section CommonPriorBelief

variable [StandardBorelSpace (∀ j, S j)] [Nonempty (∀ j, S j)]

/-- The *common-prior belief* of player `i`: the regular conditional distribution of the signal
profile given the own signal `s i`, under the prior `μ`. At types of marginal probability zero this
is an arbitrary (but fixed) version. -/
noncomputable def commonPriorBelief (μ : Measure (∀ j, S j)) [IsFiniteMeasure μ] (i : ι) :
    Kernel (S i) (∀ j, S j) :=
  condDistrib id (Function.eval i) μ

variable {μ : Measure (∀ j, S j)} [IsFiniteMeasure μ]

instance (i : ι) : IsMarkovKernel (commonPriorBelief μ i) :=
  inferInstanceAs (IsMarkovKernel (condDistrib _ _ μ))

/-- **The conditional distributions are consistent with the prior.** -/
theorem isConsistentWithPrior_commonPriorBelief :
    IsConsistentWithPrior μ (commonPriorBelief μ) := fun i ↦
  (compProd_map_condDistrib (μ := μ) (measurable_pi_apply i).aemeasurable aemeasurable_id).symm

/-- **Consistency is almost-everywhere equality with the conditional distributions.** Finite
kernels are consistent with the common prior `μ` if and only if, for every player, they agree with
the regular conditional distribution of the profile given the own signal for almost every own
signal. In particular consistent beliefs are unique up to null sets of types. This is mathlib's
`condDistrib_ae_eq_iff_measure_eq_compProd` (with `X = eval i`, `Y = id`) in the language of
common priors. -/
@[main_result, folklore]
theorem commonPriorConsistency_iff_almostEverywhereConditionalAgreement
    {κ : ∀ i, Kernel (S i) (∀ j, S j)} [∀ i, IsFiniteKernel (κ i)] :
    IsConsistentWithPrior μ κ ↔ ∀ i, commonPriorBelief μ i =ᵐ[μ.map (Function.eval i)] κ i :=
  forall_congr' fun i ↦ (condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ)
    (measurable_pi_apply i).aemeasurable aemeasurable_id (κ i)).symm

/-- Consistent beliefs agree almost everywhere with the conditional distributions. -/
theorem IsConsistentWithPrior.ae_eq_commonPriorBelief {κ : ∀ i, Kernel (S i) (∀ j, S j)}
    [∀ i, IsFiniteKernel (κ i)] (h : IsConsistentWithPrior μ κ) (i : ι) :
    κ i =ᵐ[μ.map (Function.eval i)] commonPriorBelief μ i :=
  (commonPriorConsistency_iff_almostEverywhereConditionalAgreement.mp h i).symm

/-- **Consistent beliefs are unique up to null sets of types.** -/
theorem IsConsistentWithPrior.ae_eq {κ κ' : ∀ i, Kernel (S i) (∀ j, S j)}
    [∀ i, IsFiniteKernel (κ i)] [∀ i, IsFiniteKernel (κ' i)] (h : IsConsistentWithPrior μ κ)
    (h' : IsConsistentWithPrior μ κ') (i : ι) : κ i =ᵐ[μ.map (Function.eval i)] κ' i :=
  (h.ae_eq_commonPriorBelief i).trans (h'.ae_eq_commonPriorBelief i).symm

end CommonPriorBelief

variable {μ : Measure (∀ j, S j)} {κ : ∀ i, Kernel (S i) (∀ j, S j)}

/-- **Consistent beliefs reconstruct the prior**: averaging the beliefs `κ i` over the marginal of
the own signal gives `μ`. -/
theorem IsConsistentWithPrior.bind_eq [IsFiniteMeasure μ] [∀ i, IsSFiniteKernel (κ i)]
    (h : IsConsistentWithPrior μ κ) (i : ι) : (μ.map (Function.eval i)).bind (κ i) = μ := by
  rw [← Measure.snd_compProd, ← h i, Measure.snd,
    Measure.map_map measurable_snd ((measurable_pi_apply i).prodMk measurable_id')]
  exact Measure.map_id

/-- **Consistent beliefs are concentrated on the own signal**: for almost every own signal `t`,
the belief `κ i t` is carried by the profiles `s` with `s i = t`. -/
theorem IsConsistentWithPrior.ae_ae_apply_eq [∀ i, MeasurableEq (S i)] [IsFiniteMeasure μ]
    [∀ i, IsSFiniteKernel (κ i)] (h : IsConsistentWithPrior μ κ) (i : ι) :
    ∀ᵐ t ∂μ.map (Function.eval i), ∀ᵐ s ∂κ i t, s i = t := by
  refine Measure.ae_ae_of_ae_compProd (p := fun q : S i × (∀ j, S j) ↦ q.2 i = q.1) ?_
  have hmeas : MeasurableSet {q : S i × (∀ j, S j) | q.2 i = q.1} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_fst
  rw [← h i, ae_map_iff ((measurable_pi_apply i).prodMk measurable_id').aemeasurable hmeas]
  exact ae_of_all _ fun _ ↦ rfl

variable [DecidableEq ι] in
/-- **Integrability under consistent beliefs.** If the beliefs `κ` are consistent with the prior
`μ` and `g` is integrable under `μ`, then for almost every type `t` of player `i`, the function
`s ↦ g (update s i t)` is integrable under the belief `κ i t`. -/
theorem IsConsistentWithPrior.ae_integrable_comp_update {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (∀ j, S j)} [IsFiniteMeasure μ] {κ : ∀ i, Kernel (S i) (∀ j, S j)}
    [∀ i, IsSFiniteKernel (κ i)] (h : IsConsistentWithPrior μ κ) (i : ι) {g : (∀ j, S j) → E}
    (hg : Integrable g μ) :
    ∀ᵐ t ∂μ.map (Function.eval i), Integrable (fun s ↦ g (Function.update s i t)) (κ i t) := by
  have hU : Measurable fun p : S i × (∀ j, S j) ↦ Function.update p.2 i p.1 :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  have hψ : Measurable fun s : ∀ j, S j ↦ (s i, s) := (measurable_pi_apply i).prodMk measurable_id
  have hmap : (μ.map fun s ↦ (s i, s)).map (fun p : S i × (∀ j, S j) ↦ Function.update p.2 i p.1)
      = μ := by
    rw [Measure.map_map hU hψ]
    convert Measure.map_id (μ := μ)
    funext s
    simp
  have hint : Integrable (fun p : S i × (∀ j, S j) ↦ g (Function.update p.2 i p.1))
      (μ.map fun s ↦ (s i, s)) :=
    Integrable.comp_measurable (g := g) (by rwa [hmap]) hU
  rw [h i] at hint
  exact ((Measure.integrable_compProd_iff hint.aestronglyMeasurable).1 hint).1

/-! ### Almost-everywhere Bayes–Nash equilibria -/

namespace SubjectiveBayesianGame

variable [DecidableEq ι] {A : ι → Type*}

/-- The Bayesian game with losses `loss` in which every player's belief is the common-prior belief
`commonPriorBelief μ i`. -/
noncomputable def ofCommonPrior [StandardBorelSpace (∀ j, S j)] [Nonempty (∀ j, S j)]
    (loss : ι → (∀ j, S j) → (∀ j, A j) → ℝ) (μ : Measure (∀ j, S j)) [IsFiniteMeasure μ] :
    SubjectiveBayesianGame ι S A where
  loss := loss
  belief := commonPriorBelief μ
  isMarkovKernel_belief _ := inferInstance

variable (G : SubjectiveBayesianGame ι S A)

/-- The interim losses of `σ` are integrable for almost every type: for every player `i`, for
`m i`-almost every type `t`, the loss of every action `b` against `σ` is integrable under the
belief of type `t`. -/
def IsAEInterimIntegrable (m : ∀ i, Measure (S i)) (σ : ∀ i, S i → A i) : Prop :=
  ∀ i, ∀ᵐ t ∂m i, ∀ b : A i, Integrable (fun s ↦ G.loss i (Function.update s i t)
    (Function.update (play σ (Function.update s i t)) i b)) (G.belief i t)

variable [∀ i, MeasurableSpace (A i)]

/-- `σ` is an *almost-everywhere Bayes–Nash equilibrium* with respect to the type measures `m i`:
a profile of measurable strategies with almost everywhere integrable interim losses such that, for
every player `i` and every measurable deviation `τ`, the interim loss of `m i`-almost every type
does not decrease. The null set may depend on the deviation. -/
def IsAEBayesNashEquilibrium (m : ∀ i, Measure (S i)) (σ : ∀ i, S i → A i) : Prop :=
  (∀ i, Measurable (σ i)) ∧ G.IsAEInterimIntegrable m σ ∧
    ∀ i (τ : S i → A i), Measurable τ →
      ∀ᵐ t ∂m i, G.interimLoss σ i t ≤ G.interimLoss (Function.update σ i τ) i t

variable {G} {σ : ∀ i, S i → A i}

/-- Bayes–Nash equilibria are almost-everywhere Bayes–Nash equilibria for all type measures. -/
theorem IsBayesNashEquilibrium.isAEBayesNashEquilibrium (h : G.IsBayesNashEquilibrium σ)
    (m : ∀ i, Measure (S i)) : G.IsAEBayesNashEquilibrium m σ :=
  ⟨h.1, fun i ↦ ae_of_all _ fun t b ↦ h.2.1 i t b,
    fun i τ hτ ↦ ae_of_all _ fun t ↦ h.2.2 i τ hτ t⟩

/-- **Almost-everywhere best responses give an almost-everywhere Bayes–Nash equilibrium.** If for
almost every type the equilibrium action minimizes the interim loss over all actions, then `σ` is
an almost-everywhere Bayes–Nash equilibrium. The quantifier over actions is inside the
almost-everywhere statement, so no uncountable union of null sets is needed. -/
theorem isAEBayesNashEquilibrium_of_ae_isMinOn {m : ∀ i, Measure (S i)}
    (hσ : ∀ i, Measurable (σ i)) (hint : G.IsAEInterimIntegrable m σ)
    (hbest : ∀ i, ∀ᵐ t ∂m i, IsMinOn (G.actionInterimLoss σ i t) univ (σ i t)) :
    G.IsAEBayesNashEquilibrium m σ := by
  refine ⟨hσ, hint, fun i τ _ ↦ ?_⟩
  filter_upwards [hbest i] with t ht
  rw [interimLoss_update, ← actionInterimLoss_self]
  exact ht (mem_univ _)

/-- **Ex-post equilibria are almost-everywhere Bayes–Nash equilibria**, for every system of
beliefs and all type measures, provided the interim losses are integrable almost everywhere. -/
theorem IsExPostEquilibrium.isAEBayesNashEquilibrium (h : G.IsExPostEquilibrium σ)
    (hσ : ∀ i, Measurable (σ i)) {m : ∀ i, Measure (S i)} (hint : G.IsAEInterimIntegrable m σ) :
    G.IsAEBayesNashEquilibrium m σ := by
  refine isAEBayesNashEquilibrium_of_ae_isMinOn hσ hint fun i ↦ ?_
  filter_upwards [hint i] with t ht b _
  change G.actionInterimLoss σ i t (σ i t) ≤ G.actionInterimLoss σ i t b
  refine integral_mono (ht (σ i t)) (ht b) fun s ↦ ?_
  have hplay : play σ (Function.update s i t) i = σ i t := by simp [play]
  simp only
  rw [← hplay, Function.update_eq_self]
  exact h _ i b

/-- **Congruence.** Two games whose almost-everywhere interim integrability agrees and whose
action-level interim losses agree for almost every type have the same almost-everywhere
Bayes–Nash equilibria. -/
theorem isAEBayesNashEquilibrium_congr {G' : SubjectiveBayesianGame ι S A}
    {m : ∀ i, Measure (S i)} (hint : G.IsAEInterimIntegrable m σ ↔ G'.IsAEInterimIntegrable m σ)
    (hloss : ∀ i, ∀ᵐ t ∂m i, ∀ b, G.actionInterimLoss σ i t b = G'.actionInterimLoss σ i t b) :
    G.IsAEBayesNashEquilibrium m σ ↔ G'.IsAEBayesNashEquilibrium m σ := by
  refine and_congr_right fun _ ↦ and_congr hint (forall₂_congr fun i τ ↦ imp_congr_right fun _ ↦
    Filter.eventually_congr ?_)
  filter_upwards [hloss i] with t ht
  rw [interimLoss_update, interimLoss_update, ← actionInterimLoss_self, ← actionInterimLoss_self,
    ht, ht]

/-- **Invariance under almost-everywhere changes of the beliefs.** Two games with the same losses
whose beliefs agree for almost every type have the same almost-everywhere Bayes–Nash
equilibria. -/
@[main_result, folklore]
theorem isAEBayesNashEquilibrium_congr_belief {G' : SubjectiveBayesianGame ι S A}
    {m : ∀ i, Measure (S i)} (hloss : G.loss = G'.loss)
    (hbelief : ∀ i, G.belief i =ᵐ[m i] G'.belief i) :
    G.IsAEBayesNashEquilibrium m σ ↔ G'.IsAEBayesNashEquilibrium m σ := by
  refine isAEBayesNashEquilibrium_congr ?_ fun i ↦ ?_
  · refine forall_congr' fun i ↦ Filter.eventually_congr ?_
    filter_upwards [hbelief i] with t ht
    rw [ht, hloss]
  · filter_upwards [hbelief i] with t ht b
    rw [actionInterimLoss, actionInterimLoss, ht, hloss]

/-- **All beliefs consistent with a common prior have the same almost-everywhere Bayes–Nash
equilibria.** If two Bayesian games with the same losses both have beliefs consistent with the
common prior `μ` on standard Borel signal profiles, then they have the same almost-everywhere
Bayes–Nash equilibria with respect to the marginals of the own signals. -/
@[main_result, folklore]
theorem isAEBayesNashEquilibrium_iff_of_isConsistentWithPrior [StandardBorelSpace (∀ j, S j)]
    [Nonempty (∀ j, S j)] {μ : Measure (∀ j, S j)} [IsFiniteMeasure μ]
    {G' : SubjectiveBayesianGame ι S A} (hloss : G.loss = G'.loss)
    (hG : IsConsistentWithPrior μ G.belief) (hG' : IsConsistentWithPrior μ G'.belief) :
    G.IsAEBayesNashEquilibrium (fun i ↦ μ.map (Function.eval i)) σ ↔
      G'.IsAEBayesNashEquilibrium (fun i ↦ μ.map (Function.eval i)) σ :=
  have := G.isMarkovKernel_belief
  have := G'.isMarkovKernel_belief
  isAEBayesNashEquilibrium_congr_belief hloss (hG.ae_eq hG')

end SubjectiveBayesianGame

@[deprecated (since := "2026-12-13")]
alias isConsistentWithPrior_iff_ae_eq :=
  OptimizationDynamics.commonPriorConsistency_iff_almostEverywhereConditionalAgreement

end OptimizationDynamics
