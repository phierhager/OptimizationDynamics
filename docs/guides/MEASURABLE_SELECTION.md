# Measurable selection and compact measurable optimization

[Selection](../../OptimizationDynamics/Foundations/MeasureTheory/MeasurableSpace/Selection.lean)
constructs an everywhere measurable selector for every nonempty closed-valued
Effros-measurable correspondence from an arbitrary measurable space to a Polish space
equipped with its Borel sigma-algebra. Effros measurability means that the parameters whose
fiber meets any fixed open target set form a measurable set.

`Correspondence.exists_measurable_forall_mem` is the Kuratowski–Ryll-Nardzewski theorem in
this form. The source needs no topology or measure; its sigma-algebra is not completed.
The target fibers need not be compact, bounded, or convex. The proof uses measurable
successive approximations in a countable dense target set and completeness of a compatible
metric. Empty sources, including an empty target, are handled without an artificial
nonempty-target assumption. `measurableSelection` exposes a chosen selector with its
measurability and membership proofs. Measurable parameter pullbacks preserve Effros
measurability. Lower hemicontinuity supplies it when open source sets are measurable.

[Castaing](../../OptimizationDynamics/Foundations/MeasureTheory/MeasurableSpace/Castaing.lean)
constructs a sequence `σ : ℕ → Ω → X` such that every `σ n` is measurable, every `σ n ω`
lies in the fiber `M ω`, and

```text
M ω = closure (range (fun n ↦ σ n ω)).
```

The hypotheses are the same nonempty closed Polish-valued Effros assumptions. The converse
is also proved: a countable family of measurable selectors dense in every fiber implies
Effros measurability. `castaingSeq` provides the chosen family and its three properties.
Integrable selections and the raw Aumann integral are developed in the
[multifunction-integration guide](AUMANN_INTEGRALS.md), using these selection interfaces.

[Graph](../../OptimizationDynamics/Foundations/MeasureTheory/MeasurableSpace/Graph.lean) proves
measurability of `ω ↦ Metric.infDist x (M ω)` for every fixed `x`, assuming nonempty
Effros-measurable fibers. Closedness and boundedness are not needed for this distance result.
When the target is a separable metric Borel space and the fibers are closed, the graph
`{p : Ω × X | p.2 ∈ M p.1}` is measurable in the product sigma-algebra. No completeness or
source topology is required. The proof uses the existing mathlib theorem for joint
measurability of Caratheodory functions, applied to the distance probes.

[CompactCorrespondence](../../OptimizationDynamics/Foundations/MeasureTheory/MeasurableSpace/CompactCorrespondence.lean)
proves that closed target hit sets are measurable for compact-valued Effros correspondences.
The fibers may be empty. Restricting such a correspondence to a closed target set preserves
Effros measurability, including empty restricted fibers. The ambient metric target need not
be proper, complete, or separable. The calculus also includes measurable event switches,
singleton maps from measurable functions, finite unions, and measurable parameter pullbacks.

## Measurable values and optimizers

[MeasurableMaximum](../../OptimizationDynamics/Foundations/MeasureTheory/MeasurableSpace/MeasurableMaximum.lean)
uses the existing `ParametricOptimization.minimumValue`, `maximumValue`, `minimizers`, and
`maximizers` definitions from [Berge](../../OptimizationDynamics/Foundations/Topology/Order/Berge.lean).
For `F : Ω → X → ℝ` and a fixed nonempty compact set `K` in a metric space, it assumes:

- `Ω` is a measurable space;
- `ω ↦ F ω x` is measurable for each `x ∈ K`;
- `F ω` is continuous on `K` for every `ω`.

Both existing value functions are measurable. If `X` has its Borel measurable structure,
the theorems `exists_measurable_maximizer_const` and `exists_measurable_minimizer_const`
construct measurable choices attaining those values at every parameter. Compactness and
fiber continuity supply attainment; no optimizer, unique optimum, source topology, joint
continuity, or completed measure is supplied. The ambient metric space need not be complete
or separable: restriction to the compact subtype gives the Polish target used for selection.
The objective need only be continuous on the feasible set.

The value proof reduces to a countable dense subset of the compact space. Optimizer hit
sets are countable unions of equal-value sets for compact restrictions of an open set.
This gives Effros measurability, so the closed-valued selection theorem applies. Negating
the objective gives the minimum forms without introducing parallel value definitions.
This module uses a fixed `K`. The varying-constraint theorem below requires global choice
continuity and a Polish target, while this fixed-set form needs continuity only on `K`
in an arbitrary metric ambient space.

## Parameter-dependent compact constraints

[MeasurableBerge](../../OptimizationDynamics/Foundations/MeasureTheory/MeasurableSpace/MeasurableBerge.lean)
handles `M : Ω → Set X` with a different compact feasible set at every parameter. It assumes:

- `Ω` is an arbitrary measurable space;
- `X` is a Polish metric space with its Borel sigma-algebra;
- every `M ω` is nonempty and compact, and `M` is Effros measurable;
- `ω ↦ F ω x` is measurable for every `x`, and `F ω` is continuous on `X` for every `ω`.

`measurable_maximumValue` and `measurable_minimumValue` prove measurability of the existing
Berge value functions. `isEffrosMeasurable_maximizers` and `isEffrosMeasurable_minimizers`
give measurable optimizer correspondences. `exists_measurable_maximizer` and
`exists_measurable_minimizer` construct everywhere measurable choices in those fibers.
Compactness supplies attainment; the theorems do not assume any optimum or its uniqueness.
There is no common compact container, convexity assumption, source topology, constraint
continuity, or measure completion.

The value proof evaluates the objective on a Castaing representation of `M`. The optimizer
proof uses measurable closed restrictions of the compact fibers. When a closed restriction
is nonempty, it contains an optimizer exactly when its maximum equals the unrestricted
maximum. A measurable fallback to `M` handles empty restrictions. Countably many closed
restrictions cover each open target set, giving Effros measurability and then a KRN selector.

`exists_measurable_isMinOn_of_continuous` is a separate application on sigma-compact Polish
choice spaces for jointly continuous ordered objectives. Its hypothesis explicitly supplies
attainment at every parameter. It selects among those attained minima; the compact
Caratheodory theorems above discharge attainment themselves.

## Regressions and provenance

[Products](../../OptimizationDynamics/Foundations/MeasureTheory/MeasurableSpace/Products.lean)
adds closure, continuous images, and binary and finite products to the existing Effros
calculus. The product results use nonempty closed Polish Borel fibers and their Castaing
representations. Products of the countable dense families give countable measurable
families dense in the product fibers; open hit events are their countable unions.

[ConvexCombination](../../OptimizationDynamics/Foundations/MeasureTheory/MeasurableSpace/ConvexCombination.lean)
uses measurable Berge to construct finite Caratheodory decompositions in finite-dimensional
real normed targets. For nonempty compact Effros fibers and a measurable map in their convex
hull almost everywhere, it constructs measurable weights and feasible points. The weights
form a simplex and the points are feasible everywhere; the representation agrees almost
everywhere with the input map. The source measure is arbitrary. This construction supports
the [raw Aumann purification theorem](AUMANN_INTEGRALS.md) without a measurable-projection
dependency or a supplied decomposition.

[MeasurableSelection tests](../../OptimizationDynamicsTest/Convex/MeasurableSelection.lean) cover moving
unbounded closed rays over an arbitrary measurable source, the empty-source/empty-target
case, and a compact quadratic objective with a measurable discontinuous parameter signal.
The latter has a constructed measurable optimizer, while every optimizer equals the signal
and no continuous optimizer exists. Further tests use a cost continuous only on its compact
feasible set, and prove nonattainment on a compact interval when choice continuity is dropped.

[MeasurableBerge tests](../../OptimizationDynamicsTest/Convex/MeasurableBerge.lean) construct optimizers
for moving two-point nonconvex fibers over an arbitrary measurable source and verify the
exact minimum values. These fibers, indexed over the real line, admit no fixed compact
container. A second example has a jointly continuous linear cost and a measurable constraint
that jumps at zero: its value is measurable but discontinuous, and its feasible graph is
measurable but not closed. A closed unbounded feasible ray demonstrates failure of actual
maximum attainment without compactness.

The KRN proof and the sigma-compact application are adapted from the Apache-2.0 TauCeti
selection module at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. The Castaing and compact
Caratheodory arguments are adapted from Apache-2.0 formal-papers sources at
`6fbdced1be1cb1154052f19f5ca64052e32dc819`. Their exact source paths, authors, modification
notes, and bibliography links are retained. The local proofs compile on the pinned
Lean/mathlib v4.34.1; neither newer upstream project is added as a dependency.
See the [compatibility audit](../UPSTREAM_COMPATIBILITY.md) for what was inspected and ported.
The varying-constraint, compact-restriction, and graph arguments are local extensions of
these interfaces using pinned mathlib facts; no newer dependency or duplicate value,
optimizer, correspondence, or Caratheodory definition is introduced.
