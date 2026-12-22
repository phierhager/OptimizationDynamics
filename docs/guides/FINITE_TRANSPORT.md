# Finite optimal transport: existence, gluing and value stability

[Compact](../../OptimizationDynamics/Game/Transport/Compact.lean) and
[Gluing](../../OptimizationDynamics/Game/Transport/Gluing.lean) extend the existing
`Transport.IsCoupling`, `transportCost` and `optimalTransportCost` API. They use
real arrays on arbitrary finite source and target types, including rectangular
arrays and empty types. No replacement coupling or distance is defined.

## Feasibility and actual minima

A coupling exists exactly when both marginal vectors are nonnegative and their
total masses agree. For positive total mass `M`, the proof constructs the array
`p(a)*q(b)/M`; for zero mass it proves both vectors vanish and constructs the zero
array. No strict positivity or probability normalization is assumed.

Every coupling entry is bounded by each of its two marginals. The coupling set
is closed, convex and contained in a finite product of closed bounded intervals,
so it is compact even when empty. Continuous finite real cost matrices therefore
attain their optimum whenever the constraints are feasible. The actual optimizer
and equality to the existing `optimalTransportCost` are proved from compactness;
no optimizer, optimum certificate or positive-cost hypothesis is supplied.

Constant costs equal total mass times the constant, with either sign allowed.
For feasible marginals, pointwise cost error bounded by `ε` implies optimal-value
error bounded by `M*ε`. These estimates concern the actual attained primal value.
They do not establish strong Kantorovich duality or an algorithmic convergence rate.

## Gluing and triangles

For couplings `π(a,b)` of `p,q` and `ρ(b,c)` of `q,r`, the actual joint array is

`gluingPlan q π ρ a b c = π a b * ρ b c / q b`.

When `q(b)=0`, nonnegativity and the marginal equations force the corresponding
column of `π` and row of `ρ` to vanish. The proof explicitly uses those facts to
recover both pair marginals; it does not cancel a zero denominator. Summing out
`b` then constructs a coupling of `p,r`.

A pointwise triangular bound `E(a,c) ≤ C(a,b)+D(b,c)` gives the corresponding cost
bound for this actual glued coupling. Constructing optimal plans for the two
leg problems proves the triangle bound for the existing finite primal optimal
values. The costs may have either sign and the three finite index types may differ.
Both legs must be feasible. This is a finite real-array result, not a general
measure-space disintegration or a Wasserstein metric/completeness construction.

## Independent checks

[FiniteTransport](../../OptimizationDynamicsTest/Game/FiniteTransport.lean) includes:

- Nonuniform marginals `(3/4,1/4)` and `(1/2,0,1/2)`, with a `2×3` cost matrix
  containing negative costs. A separate linear lower bound and feasible plan
  identify the exact optimum `-3/4`; the independent-product cost is `0`.
- Actual optimal-plan existence at that value, negative constant costs, and
  uniform perturbation bounds.
- Gluing through the zero intermediate state and independently calculated
  endpoint masses; the two prescribed pair marginals are retained.
- A sharp triangular value bound with a negative-cost leg.
- Zero-mass and empty-source problems.
- A checked triangular Hamming cost whose unconditional optimal-value triangle
  is false when its two legs are infeasible: their documented junk values are
  zero while the feasible endpoint problem has value one.

## Provenance and remaining scope

All nine headline results are standard finite transport, compactness and gluing
facts, tagged `@[folklore]`, with reviewed names and pinned statements. Existing
sorted matching and real-line quantile results remain unchanged.

[Finite Kantorovich duality](FINITE_KANTOROVICH.md) now constructs attained
row/column potentials for arbitrary equal nonnegative finite masses, signed
costs and zero/empty cases, with exact gaps and complementary slackness.

[Finite entropic transport](ENTROPIC_TRANSPORT.md) now constructs unique
regularized minima, quantitative probability-mass bias and log-potential
optimality. [Probability/Polish optimal-plan existence](POLISH_TRANSPORT.md) for extended
nonnegative lower-semicontinuous costs is proved separately.
[W1](WASSERSTEIN_ONE_COMPLETENESS.md) and [W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md)
are proved on complete second-countable Borel metric states. General metric-state W2 geodesic geometry, general measure-space strong transport duality, general entropic transport, Sinkhorn
convergence, Brenier maps and measure-valued
optimization/PDE objectives remain in the [P2 dependency plan](P2_FORMALIZATION.md).
[Measure gluing](WASSERSTEIN_GLUING.md) now constructs finite standard-Borel joint
laws and proves extended W1 triangles. Its exact scope is recorded separately in
the coverage ledger; the remaining metric and optimization entries stay Partial.
