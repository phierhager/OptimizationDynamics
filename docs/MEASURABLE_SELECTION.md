# Measurable selection and compact measurable optimization

[Selection](../OptimizationDynamics/ForMathlib/MeasureTheory/MeasurableSpace/Selection.lean)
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

[Castaing](../OptimizationDynamics/ForMathlib/MeasureTheory/MeasurableSpace/Castaing.lean)
constructs a sequence `σ : ℕ → Ω → X` such that every `σ n` is measurable, every `σ n ω`
lies in the fiber `M ω`, and

```text
M ω = closure (range (fun n ↦ σ n ω)).
```

The hypotheses are the same nonempty closed Polish-valued Effros assumptions. The converse
is also proved: a countable family of measurable selectors dense in every fiber implies
Effros measurability. `castaingSeq` provides the chosen family and its three properties.
These are selection and representation theorems; Aumann integration is still open.

## Measurable values and optimizers

[MeasurableMaximum](../OptimizationDynamics/ForMathlib/MeasureTheory/MeasurableSpace/MeasurableMaximum.lean)
uses the existing `ParametricOptimization.minimumValue`, `maximumValue`, `minimizers`, and
`maximizers` definitions from [Berge](../OptimizationDynamics/ForMathlib/Topology/Order/Berge.lean).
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
The compact optimization statements use a fixed `K`; a general parameter-dependent
measurable compact constraint theorem is not claimed here.

`exists_measurable_isMinOn_of_continuous` is a separate application on sigma-compact Polish
choice spaces for jointly continuous ordered objectives. Its hypothesis explicitly supplies
attainment at every parameter. It selects among those attained minima; the compact
Caratheodory theorems above discharge attainment themselves.

## Regressions and provenance

[MeasurableSelection tests](../OptimizationDynamicsTest/MeasurableSelection.lean) cover moving
unbounded closed rays over an arbitrary measurable source, the empty-source/empty-target
case, and a compact quadratic objective with a measurable discontinuous parameter signal.
The latter has a constructed measurable optimizer, while every optimizer equals the signal
and no continuous optimizer exists. Further tests use a cost continuous only on its compact
feasible set, and prove nonattainment on a compact interval when choice continuity is dropped.

The KRN proof and the sigma-compact application are adapted from the Apache-2.0 TauCeti
selection module at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. The Castaing and compact
Caratheodory arguments are adapted from Apache-2.0 formal-papers sources at
`6fbdced1be1cb1154052f19f5ca64052e32dc819`. Their exact source paths, authors, modification
notes, and bibliography links are retained. The local proofs compile on the pinned
Lean/mathlib v4.34.1; neither newer upstream project is added as a dependency.
See the [compatibility audit](UPSTREAM_COMPATIBILITY.md) for what was inspected and ported.
