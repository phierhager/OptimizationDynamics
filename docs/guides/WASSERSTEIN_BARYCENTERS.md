# Actual compact-state Wasserstein barycenters

[The barycenter module](../../OptimizationDynamics/Foundations/Probability/Wasserstein/Barycenter.lean)
constructs a barycenter of every finite family of native probability measures
on a compact second-countable Borel metric space. The state point `o` supplies a
probability law when the target family is empty. Weights are finite nonnegative
reals; normalization and positive total weight are unnecessary.

The original unbundled objective is

`wassersteinBarycenterObjective w μ ν = ∑ i, w(i) * wassersteinTwoCost ν μ(i)`.

`IsWassersteinBarycenter o w μ ν` records that every input and the output belong
to the original `secondMomentProbabilities o` set and that the actual objective
at `ν` is at most its value at every measure in that entire set. No restriction
to atomic laws, a prescribed support, a finite-dimensional parameterization,
or a selected coupling family appears in the competitor domain.

`exists_wasserstein_barycenter_of_compact` constructs such an output measure
with finite objective from the original probability targets and weights.
Compactness derives every required input and output second moment. There is
no supplied measure minimizer, weak cost semicontinuity, optimizer family,
convergent sequence, or W2 completeness assumption.

The proof minimizes over a native weak probability and a family of native pair
probabilities. Each pair has the same variable first marginal and its prescribed
original target as second marginal. These marginal equalities define a closed
subset of a compact product of weak probability spaces. Original product
couplings establish nonemptiness. The actual weighted quadratic plan cost has
derived weak lower semicontinuity, using the existing integral theorem.
Native compact minimization selects an actual compatible family.

For every competing original law, existing constructed quadratic-optimal
couplings provide a compatible family whose plan cost equals the original sum
of transport infima. Comparing against these families proves global optimality
of the selected first marginal for the original objective. Finiteness follows
from compact-state moments and the existing finite quadratic-cost bound.

`wassersteinBarycenterObjective_toReal` identifies this exact finite objective
with the weighted squared-distance objective in the already constructed
`WassersteinTwoProbability o` metric. This bridge holds on complete
second-countable Borel metric states, without compactness. The second headline,
`exists_wasserstein_metric_barycenter_of_compact`, constructs an actual minimizer
against every law in that W2 metric domain on compact states. All probability
topology, measure, moment, and W2 metric instances are the existing ones.

[The regressions](../../OptimizationDynamicsTest/Transport/WassersteinBarycenter.lean) use
the continuous compact real interval `[0,2]`. Targets are Dirac laws at `0` and
`2`, with weights `3/4` and `1/4`. The independent Dirac at `1/2` attains value
`3/4`. Native W2 triangle inequalities and an elementary squared inequality
give the same lower bound against every W2 law. Both actual existence interfaces
attain that value; the metric optimizer is neither input law, whose values are
`1` and `3`. Rescaled positive weights `3` and `1` give value `3`. Zero weights
and an empty target family test the full original-domain predicate.

The two existence headlines are recorded as folklore. All six public contracts
are statement-pinned. The construction reuses native weak compactness,
lower-semicontinuous minimization and the existing original optimal-coupling
and W2 metric foundations; it adds no separate compactness or minimization engine.

Roadmap entry 23.10 is Partial. Infinite target distributions, general noncompact-state existence, uniqueness,
structural optimality characterizations, stability, and barycenter approximation
algorithms remain in the [P2 plan](P2_FORMALIZATION.md).
