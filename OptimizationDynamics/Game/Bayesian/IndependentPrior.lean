/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Bayesian.CommonPrior
import OptimizationDynamics.Foundations.MeasureTheory.Constructions.PiUpdate
import OptimizationDynamics.Meta.Provenance

/-!
# Independent priors

If the players' signals are independent with laws `μ i`, the common prior is the product measure
`Measure.pi μ`, and player `i`'s belief about the signal profile does not depend on its own signal
except through its own coordinate: it is the product prior with the own coordinate set to the
observed signal, `independentBelief μ i t = (Measure.pi μ).map (update · i t)`. These beliefs are
consistent with the product prior (`isConsistentWithPrior_independentBelief`), at *every* type and
not only almost everywhere, so with independent signals no choice of conditional distributions is
needed.

The proof resamples one coordinate: drawing `t` from `μ i` and independently a profile `s` from
the product, the profile `update s i t` is again distributed according to the product
(`MeasureTheory.measurePreserving_update_prod`).

## Main definitions

* `independentBelief μ i`: the belief of player `i` under independent signals.

## Main results

* `isConsistentWithPrior_independentBelief`: the independent beliefs are consistent with the
  product prior.
* `SubjectiveBayesianGame.isAEBayesNashEquilibrium_iff_of_independentBelief`: under independent
  signals, the almost-everywhere Bayes–Nash equilibria do not depend on the version of the
  conditional beliefs.

## References

* [harsanyi1968c] (common priors).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
  (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- The *independent belief* of player `i` of type `t`: the product prior `Measure.pi μ` with the
own coordinate set to `t`. -/
noncomputable def independentBelief (i : ι) : Kernel (S i) (∀ j, S j) where
  toFun t := ((Measure.pi μ).map (Prod.mk t)).map fun p ↦ Function.update p.2 i p.1
  measurable' := (Measure.measurable_map _
    (measurable_update'.comp (measurable_snd.prodMk measurable_fst))).comp
    Measurable.map_prodMk_left

/-- The independent belief of type `t` is the product prior with the own coordinate set to `t`. -/
theorem independentBelief_apply (i : ι) (t : S i) :
    independentBelief μ i t = (Measure.pi μ).map fun s ↦ Function.update s i t := by
  have hU : Measurable fun p : S i × (∀ j, S j) ↦ Function.update p.2 i p.1 :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  change ((Measure.pi μ).map (Prod.mk t)).map _ = _
  rw [Measure.map_map hU measurable_prodMk_left]
  rfl

/-- Independent beliefs are probability measures. -/
instance (i : ι) : IsMarkovKernel (independentBelief μ i) :=
  ⟨fun t ↦ by
    rw [independentBelief_apply]
    infer_instance⟩

omit [DecidableEq ι] in
/-- The marginal of the own signal under the product prior is its law. -/
theorem map_eval_pi (i : ι) : (Measure.pi μ).map (Function.eval i) = μ i :=
  (measurePreserving_eval μ i).map_eq

/-- **Independent beliefs are consistent with the product prior.** -/
@[main_result, folklore]
theorem isConsistentWithPrior_independentBelief :
    IsConsistentWithPrior (Measure.pi μ) (independentBelief μ) := by
  intro i
  have hU : Measurable fun p : S i × (∀ j, S j) ↦ Function.update p.2 i p.1 :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  have hψ : Measurable fun s : ∀ j, S j ↦ (s i, s) := (measurable_pi_apply i).prodMk measurable_id
  have hΦ : Measurable fun p : S i × (∀ j, S j) ↦ (p.1, Function.update p.2 i p.1) :=
    measurable_fst.prodMk hU
  -- both sides are the law of `(t, update s i t)` for independent `t ∼ μ i`, `s ∼ Measure.pi μ`
  have hrhs : (Measure.pi μ).map (Function.eval i) ⊗ₘ independentBelief μ i =
      ((μ i).prod (Measure.pi μ)).map fun p ↦ (p.1, Function.update p.2 i p.1) := by
    rw [map_eval_pi]
    ext A hA
    rw [Measure.compProd_apply hA, Measure.map_apply hΦ hA, Measure.prod_apply (hΦ hA)]
    refine lintegral_congr fun t ↦ ?_
    rw [independentBelief_apply, Measure.map_apply measurable_update_left
      (measurable_prodMk_left hA)]
    rfl
  rw [hrhs]
  conv_lhs => rw [← (measurePreserving_update_prod μ i).map_eq]
  rw [Measure.map_map hψ hU]
  congr 1
  funext p
  simp

namespace SubjectiveBayesianGame

variable {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

/-- **Independent signals.** If a Bayesian game's beliefs are consistent with the product of the
signal laws, its almost-everywhere Bayes–Nash equilibria (with respect to the signal laws) are
those of the game with the independent beliefs. -/
theorem isAEBayesNashEquilibrium_iff_of_independentBelief {G G' : SubjectiveBayesianGame ι S A}
    {σ : ∀ i, S i → A i} [StandardBorelSpace (∀ j, S j)] [Nonempty (∀ j, S j)]
    (hloss : G.loss = G'.loss) (hG : IsConsistentWithPrior (Measure.pi μ) G.belief)
    (hG' : G'.belief = independentBelief μ) :
    G.IsAEBayesNashEquilibrium μ σ ↔ G'.IsAEBayesNashEquilibrium μ σ := by
  have h := isAEBayesNashEquilibrium_iff_of_isConsistentWithPrior (σ := σ) hloss hG
    (hG' ▸ isConsistentWithPrior_independentBelief μ)
  simpa only [map_eval_pi] using h

end SubjectiveBayesianGame

end OptimizationDynamics
