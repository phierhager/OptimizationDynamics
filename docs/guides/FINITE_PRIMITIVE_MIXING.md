# Native finite-chain irreducibility and mixing through powers

[FiniteKernelMatrix](../../OptimizationDynamics/Probability/FiniteKernelMatrix.lean)
identifies original finite stochastic rows with mathlib's `Matrix.rowStochastic`.
Native matrix multiplication agrees with `FiniteProbability.mix`; every matrix
power has probability rows. At every horizon, the converted original matrix
power is exactly the native kernel power. In particular,

```text
((toKernel K)^n)(s,{t}) = ofReal((K^n)(s,t)).
```

This bridge uses native row-stochastic submonoid closure, matrix/vector
associativity, Chapman–Kolmogorov, finite integration and singleton measure
extensionality. It introduces no new probability measure or kernel engine.
Transition powers in this API use `Matrix S S ℝ`; powers of a bare function use
pointwise multiplication instead.

[FiniteIrreducible](../../OptimizationDynamics/Probability/FiniteIrreducible.lean)
connects mathlib's existing graph and kernel definitions. Native matrix
irreducibility of original stochastic rows is equivalent to native
counting-measure irreducibility of the converted kernel. Graph irreducibility
also gives kernel irreducibility with respect to every measure on the finite
state space. The native kernel definition allows time zero; stochastic row mass
supplies positive outgoing steps and thus the positive return paths needed by
the native graph criterion. Periodic chains are permitted by this equivalence.

The [native matrix extension](../../OptimizationDynamics/Foundations/LinearAlgebra/Matrix/Primitive.lean)
proves that original graph irreducibility and positive diagonal entries imply
native primitivity. Pairwise positive powers come from the existing graph/path
criterion. Positive holding entries extend their lengths. A finite maximum
constructs a common strictly positive power. The result holds over the ordered
ring assumptions of the native matrix criterion.

[FinitePrimitive](../../OptimizationDynamics/Probability/FinitePrimitive.lean)
then constructs a positive common component of an original stochastic power.
For a reference state `a`, the minimum of its positive column gives `δ > 0` and
`K^m(s,t) ≥ δ 1_(t=a)`, with `δ ≤ 1`. Native primitivity supplies the power;
original irreducibility and positive holding entries supply primitivity too.
The exponent, minorization and invariant law are derived from original data.

[Primitive mixing](../../OptimizationDynamics/Convergence/MarkovChain/Primitive.lean)
reuses the existing Doeblin estimate on complete original transition blocks.
Original one-step nonexpansion handles the remainder, proving for all horizons

```text
l1Distance(F^n(p), F^n(q)) ≤ (1−δ)^(n/m) l1Distance(p,q),
```

where `F(p) = mix p K` and `n/m` is natural-number division. An original
invariant law has the same error bound. Positive `m` and `δ` give convergence.
The raw primitive-chain theorem constructs the unique original invariant
probability, positive block length, positive common mass, every-horizon bound
and limit. The graph-and-holding theorem constructs the same output directly
from original irreducibility, stochasticity and positive holding entries.
Neither theorem assumes a supplied invariant law, mixing rate or minorization.
`l1Distance` is twice total variation.

[Regressions](../../OptimizationDynamicsTest/Probability/PrimitiveMarkov.lean) use a lazy
three-state cycle. Every original row has a zero entry, and the test proves
that no positive one-step common minorization exists for any probability
vector. The original square has entries `1/4` and `1/2`, giving a common uniform
component of mass `3/4`. The resulting every-horizon rate is `(1/4)^(n/2)`,
including odd horizons. Original invariant equations identify the constructed
law as uniform. A native kernel-square singleton mass is computed exactly.
A periodic two-state toggle also satisfies the native irreducibility bridge
while having zero diagonal entries.

The scope is finite primitive chains and a sufficient holding criterion.
General return-time period/gcd calculus, a full aperiodicity characterization
and general-state irreducibility/mixing extensions remain further scope.
