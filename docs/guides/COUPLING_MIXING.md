# Couplings and Wasserstein mixing of actual Markov laws

[Kernel couplings](../../OptimizationDynamics/Foundations/Probability/Kernel/Coupling.lean)
reuse the existing `IsCoupling` and `wassersteinOneEDist`. An original joint
transition `C` whose coordinate marginals are the prescribed kernel rows
propagates actual joint laws with exactly the prescribed marginal-law iterates.
The two coordinates may follow different kernels in the structural theorem.

For a single original kernel `K`, a joint-row bound

`∫ d(x',y') C((x,y),d(x',y')) ≤ q d(x,y)`

implies `W₁(μ Kⁿ, ν Kⁿ) ≤ qⁿ W₁(μ,ν)` for every `n` and native initial
probability laws. The bound includes `q = 0` and infinite initial cost.
It follows by propagating each initial coupling, bounding its actual next cost,
and taking the existing infimum over all initial couplings. No optimal coupling
or supplied multi-step estimate is assumed.

The [weak-convergence bridge](../../OptimizationDynamics/Foundations/Probability/Wasserstein/Weak.lean)
uses the existing easy Lipschitz integral bound and native bounded-Lipschitz
Portmanteau. Vanishing Wasserstein-1 cost implies native weak convergence. Zero
cost separates native Borel probabilities on a metric space. Neither result
requires a new distance definition, the hard duality direction, optimal-plan
existence, or a gluing theorem.

The canonical unbundled `ProbabilityTheory.wassersteinOneEDist_eq_zero_iff`
retains its existing pseudo-extended-metric Borel measure contract. The native
probability wrapper is
`MeasureTheory.ProbabilityMeasure.wassersteinOneEDist_eq_zero_iff` and reuses
that stronger theorem. Mixing uniqueness calls this wrapper directly.

[Wasserstein mixing](../../OptimizationDynamics/Convergence/MarkovChain/Wasserstein.lean)
gives convergence when `q < 1` and the initial transport cost is finite. A native
invariant probability has a geometric Wasserstein error bound and weakly attracts
every initial law at finite transport distance. Such an invariant probability is
unique in its finite-distance class.

Callers can instead start with an original measurable random update `F(x,ξ)`
and a fixed native noise probability. [RandomMap](../../OptimizationDynamics/Foundations/Probability/Kernel/RandomMap.lean)
constructs the actual transition by sampling fresh noise and applying `F`. Its
synchronous joint transition applies the same original noise sample to both
coordinates. Measurability proves both marginal identities; a statewise
Lipschitz constant `q` derives the joint-row contraction. Dominated convergence
proves weak row continuity from statewise continuity, with arbitrary noise laws.

`Kernel.randomMap_invariant_wasserstein_mixing` also constructs the invariant
probability. Its state space is a proper, second-countable metric Borel space.
Its inputs are the original measurable update, a statewise Lipschitz constant
`q < 1`, an anchor `o`, and a finite bound `b` on
`E[d(F(o,ξ),o)]`. The original update derives the distance drift
`E[d(F(x,ξ),o)] ≤ q d(x,o) + b`. The proved Foster–Lyapunov theorem constructs
an invariant probability with first moment at most `b/(1-q)`. It is unique among
finite-first-moment invariant probabilities. Every finite-first-moment initial
law satisfies the geometric Wasserstein bound and converges weakly to that same
constructed probability. No invariant law, tightness assumption, or coupling
certificate is supplied by the caller.

The [regressions](../../OptimizationDynamicsTest/Transport/WassersteinMixing.lean) use
`F(x,ξ) = x/2 + ξ` with standard Gaussian noise of unbounded support. The actual
row is proved to be Gaussian with mean `x/2`, the shared-noise marginals are
verified, and actual iterated laws satisfy the geometric bound from arbitrary
starting states. The invariant law is constructed from the original data and
attracts every point-started law. State-independent sampling tests the zero-rate
case. At the boundary `q = 1`, the identity update preserves two laws at distance
one, so neither mixing nor uniqueness follows.

[Actual sampled coordinate laws](SAMPLED_LAWS_AND_GLUING.md), including stationary
controlled coordinates, agree with the original kernel-law iterations and
inherit their Wasserstein and weak mixing estimates. The same guide records an
explicit conditional-product triple retaining both original adjacent pair laws,
alongside the broader [finite measure gluing theorem](WASSERSTEIN_GLUING.md).
[W1 completeness](WASSERSTEIN_ONE_COMPLETENESS.md) constructs actual limits in
the finite-first-moment metric on complete second-countable Borel metric states.

General measurable coupling selection and infinite-mass gluing,
noncontractive Wasserstein mixing, and raw invariant-law construction on
nonproper complete state spaces remain further scope. The taxonomy adds the
`markovChain` problem and `wassersteinOne` convergence mode while preserving all
existing keys.
