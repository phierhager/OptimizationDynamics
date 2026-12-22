# A genuine finite-first-moment W1 metric

[Separation](../../OptimizationDynamics/Foundations/Probability/Wasserstein/Separation.lean)
and [One](../../OptimizationDynamics/Foundations/Probability/Wasserstein/One.lean)
extend the existing measure coupling, extended W1 and real W1 definitions. The
metric axioms are proved from transport; no metric or separation certificate is
an input.

## Separation and Dirac transport

For Borel probability measures on a pseudo-extended metric space,

`wassersteinOneEDist p q = 0 ↔ p = q`.

No moment, countability, completeness, standard Borel or optimal-plan hypothesis
is needed for separation. The existing easy Kantorovich–Rubinstein bound makes
all bounded Lipschitz expectations agree. Native Portmanteau then makes the
constant probability sequence converge weakly to the other measure; native
Hausdorff uniqueness of weak limits proves equality.

The real-valued equivalence additionally requires the extended cost to be
finite. Its necessity is checked on a genuine extended two-point space:
distinct Dirac probabilities at infinite distance have real W1 value zero.

Transport from a probability to `δ_b` has exactly its first-moment cost about
`b`, including infinite moments. The actual constant-map measure
`p.map (fun x ↦ (x,b))` is proved to be a coupling and to attain that value.
This calculation requires measurable opens and measurable singletons, without
countability or an optimal-plan assumption.

## The moment domain and metric

`WassersteinOneProbability o` stores a native `ProbabilityMeasure X` and a proof
that its first moment about `o` is finite. On a second-countable metric space
with Borel measurable structure that is standard Borel, this record has an
actual `EMetricSpace` and `MetricSpace` structure. Triangle comes from the
constructed measure gluing, separation from the result above, and finite first
moments make every extended distance finite.

The public contracts identify both distances exactly:

- `edist μ ν = wassersteinOneEDist μ.toProbabilityMeasure ν.toProbabilityMeasure`.
- `dist μ ν = wassersteinOneDist μ.toProbabilityMeasure ν.toProbabilityMeasure`.

The metric axioms follow from these existing transport costs. Finite first
moments are independent of the basepoint: changing `o` to `z` adds at most
`edist o z` to the moment. `rebaseIsometryEquiv o z` constructs an actual
isometric equivalence that preserves the underlying native probability measure.
The actual Dirac probabilities give an isometric embedding of the state space.

The projection to native probability measures is proved continuous for their
weak-convergence topology. The proof uses the quantitative real Lipschitz
expectation bound and native Portmanteau. No converse characterization of W1
convergence is supplied here.

## Independent checks and provenance

[WassersteinOneMetric](../../OptimizationDynamicsTest/Transport/WassersteinOneMetric.lean)
checks a probability with half its mass at `1` and half at `3`. Its W1 distance
to `δ₀` is exactly `2`; set evaluation independently distinguishes the measures.
Changing the moment basepoint from `0` to `100` preserves both the probability
and this distance. Other checks prove unboundedness of the real Dirac image,
construct the metric over the incomplete space `ℚ`, and check the real
infinite-cost separation counterexample described above.

The six headline results are standard separation, moment and metric facts,
tagged `@[folklore]`, with reviewed names. They and nine supporting construction
contracts are pinned. The implementation reuses native probability measures,
weak topology, bounded continuous functions, Portmanteau, and extended-to-real
metric conversion at the pinned mathlib revision.

## Remaining scope

The [unbundled weak bridge](../../OptimizationDynamics/Foundations/Probability/Wasserstein/Weak.lean)
also derives native weak convergence from vanishing extended W1 cost along any
countably generated filter, on pseudo-extended metric states with measurable
opens. Neither law needs a finite first moment. It uses the original easy
Lipschitz bound and native bounded-Lipschitz Portmanteau. The existing more
general canonical Borel-measure separation theorem and its statement remain
unchanged; its native-probability wrapper has a separate namespace.

[General probability/Polish optimal plans](POLISH_TRANSPORT.md) are constructed
for extended nonnegative lower-semicontinuous costs. [Constructed transport limits
and W1 completeness](WASSERSTEIN_ONE_COMPLETENESS.md) prove completeness of this
actual metric on complete second-countable Borel metric states, deriving the
limit probability and its finite moment from original adjacent couplings.
A characterization of W1 convergence by weak convergence and moment
control and general Wp geometry remain unproved. [Extended W2 geometry and
the actual second-moment metric](WASSERSTEIN_TWO.md) are proved. No complete-space instance
is assumed in constructing the W2 metric domain; [W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md)
is proved separately under complete-state hypotheses. [Banach W2 displacement geodesics and convex potential inequalities](DISPLACEMENT_GEODESICS.md)
are constructed. General measure optimization, general geodesic states,
entropy/interaction displacement convexity, JKO minimizer existence and PDE limits remain in the
[P2 dependency plan](P2_FORMALIZATION.md). Roadmap entry 23.01 stays Partial.
