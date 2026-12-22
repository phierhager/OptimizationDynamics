/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Bayesian.Subjective
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Bayes–Nash equilibria under perturbations

Two robustness properties of Bayes–Nash equilibria of Bayesian games with subjective beliefs.

* **Belief perturbations.** If the beliefs of two games with the same losses are within
  Wasserstein-1 distance `δ` of each other and the integrand of every interim loss is
  `L`-Lipschitz in the signal profile, the interim losses differ by at most `L δ`. Hence every
  `ε`-Bayes–Nash equilibrium of one game is an `(ε + 2 L δ)`-Bayes–Nash equilibrium of the other.
* **Limits.** If `σ n` is an `ε n`-Bayes–Nash equilibrium of `G n`, `ε n → 0`, and the interim
  losses of `G n` along `σ n` converge to those of `G` along `σ`, at every type and every action,
  then `σ` is a Bayes–Nash equilibrium of `G` (provided it is measurable with integrable interim
  losses). In applications the convergence of the strategies comes from a selection theorem (Helly)
  and the convergence of interim losses from continuity of the payoffs away from ties.

## Main results

* `OptimizationDynamics.SubjectiveBayesianGame.abs_actionInterimLoss_sub_le`.
* `SubjectiveBayesianGame.IsApproxBayesNashEquilibrium.of_wassersteinOneEDist_le`.
* `OptimizationDynamics.IsApproxMinOn.isMinOn_of_tendsto` shows that approximate minimizers
  converge to minimizers.
* `OptimizationDynamics.SubjectiveBayesianGame.isBayesNashEquilibrium_of_tendsto`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

/-- **Limits of approximate minimizers.** If `a n` minimizes `f n` over `s` up to `ε n → 0`, and
`f n` converges to `g` at every point of `s` and along `a n` to `g a₀`, then `a₀` minimizes `g`
over `s`. -/
theorem IsApproxMinOn.isMinOn_of_tendsto {κ α : Type*} {l : Filter κ} [l.NeBot]
    {f : κ → α → ℝ} {g : α → ℝ} {s : Set α} {a : κ → α} {a₀ : α} {ε : κ → ℝ}
    (h : ∀ᶠ n in l, IsApproxMinOn (ε n) (f n) s (a n)) (hε : Tendsto ε l (𝓝 0))
    (ha : Tendsto (fun n ↦ f n (a n)) l (𝓝 (g a₀)))
    (hb : ∀ b ∈ s, Tendsto (fun n ↦ f n b) l (𝓝 (g b))) : IsMinOn g s a₀ := fun b hb' ↦ by
  have := (hb b hb').add hε
  rw [add_zero] at this
  exact le_of_tendsto_of_tendsto ha this (h.mono fun n hn ↦ hn b hb')

namespace SubjectiveBayesianGame

variable {ι : Type*} [DecidableEq ι] {S A : ι → Type*} [∀ i, MeasurableSpace (S i)]

/-! ### Belief perturbations -/

section Wasserstein

variable [Fintype ι] [∀ i, PseudoEMetricSpace (S i)] {G G' : SubjectiveBayesianGame ι S A}
  {σ : ∀ i, S i → A i} {L : ℝ≥0}

/-- **Interim losses under belief perturbations.** If two games have the same losses, and the
integrand of the interim loss of type `t` playing `b` is `L`-Lipschitz in the signal profile
(sup metric) and integrable under both beliefs, the interim losses differ by at most `L` times
the Wasserstein-1 distance of the beliefs. -/
theorem abs_actionInterimLoss_sub_le (hloss : G'.loss = G.loss) (i : ι) (t : S i) (b : A i)
    (hL : LipschitzWith L fun s ↦ G.loss i (Function.update s i t)
      (Function.update (play σ (Function.update s i t)) i b))
    (hint : G.IsInterimIntegrable σ) (hint' : G'.IsInterimIntegrable σ)
    (hW : wassersteinOneEDist (G.belief i t) (G'.belief i t) ≠ ∞) :
    |G.actionInterimLoss σ i t b - G'.actionInterimLoss σ i t b| ≤
      L * wassersteinOneDist (G.belief i t) (G'.belief i t) := by
  have := G.isMarkovKernel_belief i
  have := G'.isMarkovKernel_belief i
  have h := norm_integral_sub_le_mul_wassersteinOneDist hL (hint i t b)
    (by simpa [hloss] using hint' i t b) hW
  simpa [actionInterimLoss, hloss, Real.norm_eq_abs] using h

/-- **Bayes–Nash equilibria under belief perturbations.** Let `G` and `G'` have the same losses
and beliefs within Wasserstein-1 distance `δ` at every type, and let the integrands of the interim
losses along `σ` be `L`-Lipschitz in the signal profile. Then every `ε`-Bayes–Nash equilibrium
`σ` of `G` with integrable interim losses in `G'` is an `(ε + 2 L δ)`-Bayes–Nash equilibrium of
`G'`. -/
@[main_result, folklore]
theorem IsApproxBayesNashEquilibrium.of_wassersteinOneEDist_le [∀ i, MeasurableSpace (A i)]
    {ε δ : ℝ} (h : G.IsApproxBayesNashEquilibrium ε σ) (hloss : G'.loss = G.loss)
    (hint' : G'.IsInterimIntegrable σ)
    (hL : ∀ i t b, LipschitzWith L fun s ↦ G.loss i (Function.update s i t)
      (Function.update (play σ (Function.update s i t)) i b))
    (hδ : 0 ≤ δ)
    (hW : ∀ i t, wassersteinOneEDist (G.belief i t) (G'.belief i t) ≤ ENNReal.ofReal δ) :
    G'.IsApproxBayesNashEquilibrium (ε + 2 * (L * δ)) σ := by
  rw [isApproxBayesNashEquilibrium_iff] at h ⊢
  refine ⟨h.1, hint', fun i t ↦ ?_⟩
  have hfin : ∀ i t, wassersteinOneEDist (G.belief i t) (G'.belief i t) ≠ ∞ :=
    fun i t ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hW i t)
  refine (h.2.2 i t).of_abs_sub_le (mem_univ _) fun b _ ↦ ?_
  refine (abs_actionInterimLoss_sub_le hloss i t b (hL i t b) h.2.1 hint' (hfin i t)).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ (hW i t)) L.2

end Wasserstein

/-! ### Limits of approximate equilibria -/

/-- **Limits of approximate Bayes–Nash equilibria are Bayes–Nash equilibria.** Let `σ n` be an
`ε n`-Bayes–Nash equilibrium of `G n` with `ε n → 0` along a nontrivial filter. If, at every type
and action, the interim losses of `G n` along `σ n` converge to those of `G` along `σ` (both for
the equilibrium action and for every deviation), and `σ` is measurable with integrable interim
losses, then `σ` is a Bayes–Nash equilibrium of `G`. -/
@[main_result, folklore]
theorem isBayesNashEquilibrium_of_tendsto [∀ i, MeasurableSpace (A i)] {κ : Type*}
    {l : Filter κ} [l.NeBot] {Gs : κ → SubjectiveBayesianGame ι S A}
    {G : SubjectiveBayesianGame ι S A} {σs : κ → ∀ i, S i → A i} {σ : ∀ i, S i → A i}
    {ε : κ → ℝ} (h : ∀ᶠ n in l, (Gs n).IsApproxBayesNashEquilibrium (ε n) (σs n))
    (hε : Tendsto ε l (𝓝 0)) (hσ : ∀ i, Measurable (σ i)) (hint : G.IsInterimIntegrable σ)
    (hloss : ∀ i t, Tendsto (fun n ↦ (Gs n).interimLoss (σs n) i t) l (𝓝 (G.interimLoss σ i t)))
    (hdev : ∀ i t b, Tendsto (fun n ↦ (Gs n).actionInterimLoss (σs n) i t b) l
      (𝓝 (G.actionInterimLoss σ i t b))) :
    G.IsBayesNashEquilibrium σ := by
  rw [isBayesNashEquilibrium_iff]
  refine ⟨hσ, hint, fun i t ↦ IsApproxMinOn.isMinOn_of_tendsto (a := fun n ↦ σs n i t)
    (h.mono fun n hn ↦ ((isApproxBayesNashEquilibrium_iff.1 hn).2.2 i t)) hε ?_
    fun b _ ↦ hdev i t b⟩
  simpa only [actionInterimLoss_self] using hloss i t

end SubjectiveBayesianGame

end OptimizationDynamics
