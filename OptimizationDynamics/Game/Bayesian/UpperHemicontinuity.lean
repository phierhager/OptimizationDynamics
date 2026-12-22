/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Bayesian.Subjective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Game.Bayesian.ExAnte
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Bounded.Lipschitz
import OptimizationDynamics.Foundations.Probability.Kernel.WeakContinuity
public import OptimizationDynamics.Game.Stability

/-!
# Upper hemicontinuity of Bayes–Nash equilibria

Bayes–Nash equilibria of a family of Bayesian games depend upper hemicontinuously on the
parameter: limits of equilibria of nearby games are equilibria, and the equilibrium sets do not
explode. This file proves three versions; none of them asserts that equilibria exist.

* *Interim, abstract.* If the interim loss `L x i t σ b` of type `t` of player `i` playing `b`
  against the profile `σ` is jointly continuous in the parameter `x`, the profile `σ` (product
  topology on strategies, i.e. pointwise convergence) and `b`, and actions range over compact
  spaces, then the correspondence of profiles in which every type plays an interim best
  response is upper hemicontinuous with compact values.
* *Finitely many signals.* For a family of Bayesian games with subjective beliefs, finitely many
  players and signals, losses continuous in the parameter and the actions and belief weights
  continuous in the parameter, the Bayes–Nash equilibrium correspondence is upper hemicontinuous
  with compact values.
* *Continuous types, common prior.* Types are drawn from a compact space `Ω` according to a prior
  `μ x` that varies weakly continuously with the parameter, player `i` observes `obs i ω`, and
  strategies are bounded continuous functions `T i →ᵇ A i` restricted to a closed compact set
  `S i` (for instance the `K`-Lipschitz functions with values in a compact set, compact by
  Arzelà–Ascoli). If the ex-post losses are jointly continuous, the Nash correspondence of the
  ex-ante game is upper hemicontinuous with compact values. Densities varying continuously
  with respect to a fixed finite measure are a special case (`continuous_of_eq_withDensity`).

## Main definitions

* `OptimizationDynamics.interimBestResponseCorrespondence L x` consists of profiles in which every
  type plays an interim best response.
* `OptimizationDynamics.SubjectiveBayesianGame.bayesNashCorrespondence G x`.
* `OptimizationDynamics.exAnteLoss μ obs ℓ i σ`: the ex-ante expected loss under a common prior.

## Main results

* `OptimizationDynamics.upperHemicontinuous_interimBestResponseCorrespondence`.
* `OptimizationDynamics.SubjectiveBayesianGame.upperHemicontinuous_bayesNashCorrespondence`.
* `OptimizationDynamics.upperHemicontinuous_nashCorrespondence_exAnteLoss` and its
  Lipschitz-strategy form
  `OptimizationDynamics.upperHemicontinuous_nashCorrespondence_exAnteLoss_lipschitz`.

## Implementation notes

The continuous-type results concern pure strategies restricted to a compact set and Nash
equilibria of the ex-ante game, in which a player may deviate only to strategies in its compact
set; they do not involve the interim definition of `SubjectiveBayesianGame`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal BoundedContinuousFunction

namespace OptimizationDynamics

/-! ### The abstract interim correspondence -/

section Interim

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {S A : ι → Type*}
  [∀ i, TopologicalSpace (A i)]

/-- The *interim best-response correspondence* of a family of interim losses
`L x i t σ b` (the loss of type `t` of player `i` playing `b` against the profile `σ`): the
profiles in which every type of every player plays a best response. -/
def interimBestResponseCorrespondence (L : X → ∀ i, S i → (∀ j, S j → A j) → A i → ℝ) (x : X) :
    Set (∀ j, S j → A j) :=
  {σ | ∀ i t, IsMinOn (L x i t σ) univ (σ i t)}

variable {L : X → ∀ i, S i → (∀ j, S j → A j) → A i → ℝ}

/-- If the interim losses are jointly continuous, the graph of the interim best-response
correspondence is closed. -/
theorem isClosed_graph_interimBestResponseCorrespondence
    (hL : ∀ i t, Continuous fun p : X × (∀ j, S j → A j) × A i ↦ L p.1 i t p.2.1 p.2.2) :
    IsClosed {p : X × (∀ j, S j → A j) | p.2 ∈ interimBestResponseCorrespondence L p.1} := by
  have : {p : X × (∀ j, S j → A j) | p.2 ∈ interimBestResponseCorrespondence L p.1} =
      ⋂ i, ⋂ t, ⋂ b, {p | L p.1 i t p.2 (p.2 i t) ≤ L p.1 i t p.2 b} := by
    ext p
    simp [interimBestResponseCorrespondence, IsMinOn, IsMinFilter]
  rw [this]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ isClosed_iInter fun b ↦
    isClosed_le ((hL i t).comp (f := fun p : X × (∀ j, S j → A j) ↦ (p.1, p.2, p.2 i t))
      (by fun_prop)) ((hL i t).comp (f := fun p : X × (∀ j, S j → A j) ↦ (p.1, p.2, b))
      (by fun_prop))

/-- **Upper hemicontinuity of interim best responses.** If the interim losses are jointly
continuous in the parameter, the profile (pointwise convergence of strategies) and the own action,
and the action spaces are compact, then the interim best-response correspondence is upper
hemicontinuous. -/
@[main_result, folklore]
theorem upperHemicontinuous_interimBestResponseCorrespondence [∀ i, CompactSpace (A i)]
    (hL : ∀ i t, Continuous fun p : X × (∀ j, S j → A j) × A i ↦ L p.1 i t p.2.1 p.2.2) :
    UpperHemicontinuous (interimBestResponseCorrespondence L) :=
  upperHemicontinuous_of_isClosed_graph (isClosed_graph_interimBestResponseCorrespondence hL)

/-- Under the same hypotheses, the values of the interim best-response correspondence are compact
(possibly empty). -/
theorem isCompact_interimBestResponseCorrespondence [∀ i, CompactSpace (A i)]
    (hL : ∀ i t, Continuous fun p : X × (∀ j, S j → A j) × A i ↦ L p.1 i t p.2.1 p.2.2)
    (x : X) : IsCompact (interimBestResponseCorrespondence L x) :=
  ((isClosed_graph_interimBestResponseCorrespondence hL).preimage
    (Continuous.prodMk_right x)).isCompact

end Interim

/-! ### Bayesian games with finitely many signals -/

namespace SubjectiveBayesianGame

variable {X : Type*} {ι : Type*} [DecidableEq ι] {S A : ι → Type*}
  [∀ i, MeasurableSpace (S i)]

/-- The *Bayes–Nash equilibrium correspondence* of a family of Bayesian games. -/
def bayesNashCorrespondence [∀ i, MeasurableSpace (A i)] (G : X → SubjectiveBayesianGame ι S A)
    (x : X) : Set (∀ i, S i → A i) :=
  {σ | (G x).IsBayesNashEquilibrium σ}

variable [Finite ι] [∀ i, Finite (S i)] [∀ i, MeasurableSingletonClass (S i)]

omit [Finite ι] [∀ i, Finite (S i)] in
/-- With finitely many players and signals, the interim loss is a finite sum over signal
profiles weighted by the belief. -/
theorem actionInterimLoss_eq_sum [Fintype ι] [∀ i, Fintype (S i)]
    (G : SubjectiveBayesianGame ι S A) (σ : ∀ i, S i → A i) (i : ι) (t : S i) (b : A i) :
    G.actionInterimLoss σ i t b = ∑ s, (G.belief i t).real {s} *
      G.loss i (Function.update s i t) (Function.update (play σ (Function.update s i t)) i b) := by
  have := G.isMarkovKernel_belief i
  rw [actionInterimLoss, integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

theorem continuous_actionInterimLoss [TopologicalSpace X] [∀ i, TopologicalSpace (A i)]
    {G : X → SubjectiveBayesianGame ι S A}
    (hloss : ∀ i s, Continuous fun p : X × (∀ j, A j) ↦ (G p.1).loss i s p.2)
    (hbelief : ∀ i t s, Continuous fun x ↦ ((G x).belief i t).real {s}) (i : ι) (t : S i) :
    Continuous fun p : X × (∀ j, S j → A j) × A i ↦
      (G p.1).actionInterimLoss p.2.1 i t p.2.2 := by
  have := Fintype.ofFinite ι
  have : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  simp_rw [actionInterimLoss_eq_sum]
  refine continuous_finsetSum _ fun s _ ↦ ((hbelief i t s).comp continuous_fst).mul ?_
  refine (hloss i (Function.update s i t)).comp (f := fun p : X × (∀ j, S j → A j) × A i ↦
    (p.1, Function.update (play p.2.1 (Function.update s i t)) i p.2.2)) ?_
  refine continuous_fst.prodMk (Continuous.update (continuous_pi fun j ↦ ?_) i
    (continuous_snd.comp continuous_snd))
  exact (continuous_apply _).comp ((continuous_apply j).comp (continuous_fst.comp continuous_snd))

/-- With finitely many players and signals, the Bayes–Nash correspondence is the interim
best-response correspondence of the interim losses. -/
theorem bayesNashCorrespondence_eq [∀ i, MeasurableSpace (A i)]
    (G : X → SubjectiveBayesianGame ι S A) :
    bayesNashCorrespondence G =
      interimBestResponseCorrespondence fun x i t σ b ↦ (G x).actionInterimLoss σ i t b := by
  ext x σ
  simp only [bayesNashCorrespondence, interimBestResponseCorrespondence, mem_ofPred_eq,
    isBayesNashEquilibrium_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨fun i ↦ measurable_of_countable _,
    isInterimIntegrable_of_finite _ σ, h⟩⟩

/-- **Upper hemicontinuity of Bayes–Nash equilibria, finitely many signals.** Consider a family
`G x` of Bayesian games with subjective beliefs, finitely many players and signals and compact
action spaces, whose losses are continuous in the parameter and the action profile and whose belief
weights are continuous in the parameter. Then the Bayes–Nash equilibrium correspondence is upper
hemicontinuous (strategies carry the topology of pointwise convergence). -/
@[main_result, folklore]
theorem upperHemicontinuous_bayesNashCorrespondence [TopologicalSpace X]
    [∀ i, MeasurableSpace (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {G : X → SubjectiveBayesianGame ι S A}
    (hloss : ∀ i s, Continuous fun p : X × (∀ j, A j) ↦ (G p.1).loss i s p.2)
    (hbelief : ∀ i t s, Continuous fun x ↦ ((G x).belief i t).real {s}) :
    UpperHemicontinuous (bayesNashCorrespondence G) := by
  rw [bayesNashCorrespondence_eq]
  exact upperHemicontinuous_interimBestResponseCorrespondence
    (continuous_actionInterimLoss hloss hbelief)

/-- Under the same hypotheses, every value of the Bayes–Nash
correspondence is compact (possibly empty). -/
theorem isCompact_bayesNashCorrespondence [TopologicalSpace X] [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {G : X → SubjectiveBayesianGame ι S A}
    (hloss : ∀ i s, Continuous fun p : X × (∀ j, A j) ↦ (G p.1).loss i s p.2)
    (hbelief : ∀ i t s, Continuous fun x ↦ ((G x).belief i t).real {s}) (x : X) :
    IsCompact (bayesNashCorrespondence G x) := by
  rw [bayesNashCorrespondence_eq]
  exact isCompact_interimBestResponseCorrespondence (continuous_actionInterimLoss hloss hbelief) x

end SubjectiveBayesianGame

/-! ### Continuous types and a common prior -/

section ExAnte

variable {ι Ω : Type*} {T A : ι → Type*} [MeasurableSpace Ω]

/-- The *ex-ante loss* of player `i` under a common prior `μ` on type profiles `ω ∈ Ω`, when
player `j` observes `obs j ω` and plays the strategy `σ j`, and `ℓ i ω a` is the ex-post loss. -/
noncomputable def exAnteLoss (μ : Measure Ω) (obs : ∀ i, Ω → T i)
    (ℓ : ι → Ω → (∀ j, A j) → ℝ) (i : ι) (σ : ∀ j, T j → A j) : ℝ :=
  ∫ ω, ℓ i ω (fun j ↦ σ j (obs j ω)) ∂μ

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  [∀ i, TopologicalSpace (T i)] [∀ i, PseudoMetricSpace (A i)] {X : Type*} [TopologicalSpace X]

/-- The ex-ante loss is jointly continuous in the parameter and the strategy profile (uniform
topology on bounded continuous strategies) if the prior varies weakly continuously, the
observations are continuous and the ex-post losses are jointly continuous. -/
theorem continuous_exAnteLoss {μ : X → ProbabilityMeasure Ω} (hμ : Continuous μ)
    {obs : ∀ i, Ω → T i} (hobs : ∀ i, Continuous (obs i)) {ℓ : X → ι → Ω → (∀ j, A j) → ℝ}
    (hℓ : ∀ i, Continuous fun p : X × Ω × (∀ j, A j) ↦ ℓ p.1 i p.2.1 p.2.2) (i : ι) :
    Continuous fun p : X × (∀ j, T j →ᵇ A j) ↦
      exAnteLoss (μ p.1) obs (ℓ p.1) i fun j ↦ p.2 j := by
  unfold exAnteLoss
  refine continuous_integral_of_continuous_probabilityMeasure (hμ.comp continuous_fst)
    (F := fun q : (X × (∀ j, T j →ᵇ A j)) × Ω ↦ ℓ q.1.1 i q.2 fun j ↦ q.1.2 j (obs j q.2)) ?_
  refine (hℓ i).comp (f := fun q : (X × (∀ j, T j →ᵇ A j)) × Ω ↦
    (q.1.1, q.2, fun j ↦ q.1.2 j (obs j q.2))) ?_
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk
    (continuous_pi fun j ↦ ?_))
  have := hobs j
  fun_prop

variable [DecidableEq ι]

/-- **Upper hemicontinuity of ex-ante equilibria with continuous types.** Types are drawn from a
compact space according to a prior varying weakly continuously with the parameter, each player
observes a continuous signal of the type profile, and strategies are bounded continuous functions
restricted to closed compact sets `S i`. If the ex-post losses are jointly continuous, the Nash
correspondence of the ex-ante game is upper hemicontinuous. -/
@[main_result, folklore]
theorem upperHemicontinuous_nashCorrespondence_exAnteLoss {μ : X → ProbabilityMeasure Ω}
    (hμ : Continuous μ) {obs : ∀ i, Ω → T i} (hobs : ∀ i, Continuous (obs i))
    {ℓ : X → ι → Ω → (∀ j, A j) → ℝ}
    (hℓ : ∀ i, Continuous fun p : X × Ω × (∀ j, A j) ↦ ℓ p.1 i p.2.1 p.2.2)
    {S : ∀ i, Set (T i →ᵇ A i)} (hS : ∀ i, IsClosed (S i)) (hSc : ∀ i, IsCompact (S i)) :
    UpperHemicontinuous (Game.nashCorrespondence S fun x i σ ↦
      exAnteLoss (μ x) obs (ℓ x) i fun j ↦ σ j) :=
  Game.upperHemicontinuous_nashCorrespondence hS hSc (continuous_exAnteLoss hμ hobs hℓ)

end ExAnte

section Lipschitz

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω] {X : Type*} [TopologicalSpace X]

/-- **Ex-ante equilibria in Lipschitz strategies.** With compact metric type spaces, the
strategies of player `i` ranging over the `K i`-Lipschitz functions with values in a compact set
`C i`, a weakly continuous prior and jointly continuous ex-post losses, the Nash correspondence of
the ex-ante game is upper hemicontinuous with compact values. -/
@[main_result, folklore]
theorem upperHemicontinuous_nashCorrespondence_exAnteLoss_lipschitz {T A : ι → Type*}
    [∀ i, PseudoMetricSpace (T i)] [∀ i, CompactSpace (T i)] [∀ i, MetricSpace (A i)]
    {μ : X → ProbabilityMeasure Ω} (hμ : Continuous μ) {obs : ∀ i, Ω → T i}
    (hobs : ∀ i, Continuous (obs i)) {ℓ : X → ι → Ω → (∀ j, A j) → ℝ}
    (hℓ : ∀ i, Continuous fun p : X × Ω × (∀ j, A j) ↦ ℓ p.1 i p.2.1 p.2.2)
    {C : ∀ i, Set (A i)} (hC : ∀ i, IsCompact (C i)) (K : ι → ℝ≥0) :
    UpperHemicontinuous (Game.nashCorrespondence
        (fun i ↦ {f : T i →ᵇ A i | (∀ x, f x ∈ C i) ∧ LipschitzWith (K i) f})
        fun x i σ ↦ exAnteLoss (μ x) obs (ℓ x) i fun j ↦ σ j) ∧
      ∀ x, IsCompact (Game.nashCorrespondence
        (fun i ↦ {f : T i →ᵇ A i | (∀ x, f x ∈ C i) ∧ LipschitzWith (K i) f})
        (fun x i σ ↦ exAnteLoss (μ x) obs (ℓ x) i fun j ↦ σ j) x) := by
  have hSc := fun i ↦
    BoundedContinuousFunction.arzelaAscoli_lipschitz (α := T i) (hC i) (K i)
  exact ⟨upperHemicontinuous_nashCorrespondence_exAnteLoss hμ hobs hℓ
      (fun i ↦ (hSc i).isClosed) hSc,
    Game.isCompact_nashCorrespondence (fun i ↦ (hSc i).isClosed) hSc
      (continuous_exAnteLoss hμ hobs hℓ)⟩

end Lipschitz

end OptimizationDynamics
