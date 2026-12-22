# Actual discrete McKean–Vlasov laws

[McKeanVlasov](../../OptimizationDynamics/Probability/McKeanVlasov.lean) constructs
law-dependent discrete dynamics on complete second-countable Borel metric state
spaces. States are actual native probabilities with finite first moment, in the
already constructed original W1 metric. Noise needs only a measurable space
and a native probability.

`McKeanVlasovUpdate` stores original point-update data:

- An update `F μ (x,ξ)` depending on the current law, state and noise.
- Joint measurability in state and noise for each fixed law.
- Finite nonnegative state and law sensitivities `a` and `b`, with the original
  pointwise estimate `d(F μ (x,ξ), F ν (y,ξ)) ≤ a d(x,y) + b W1(μ,ν)`.
- One finite original noise-displacement moment at the reference law `δ_o`
  and reference state `o`.

It does not store a probability update, a path law, output moments, a
probability-level contraction, a stationary law or a completeness certificate.

## Derived law evolution and actual paths

`transition μ` is the existing random-map kernel for the original frozen-law
update `F μ`. `lawUpdate μ` applies that kernel to the same original `μ`.
The proved moment estimate is

`moment(lawUpdate μ) ≤ a moment(μ) + b W1(μ,δ_o) + E[d(F δ_o (o,ξ),o)]`.

The original input moment, finite W1 distance and single noise moment derive
the finite output moment. `step` therefore maps the entire original P1 domain
to itself. This construction needs no strict contraction.

A common original noise sample couples updates with two different current-law
arguments. The existing kernel composition theorem propagates an attained
original initial coupling. Integrating the pointwise estimate proves that the
actual nonlinear law step is `(a+b)`-Lipschitz in the original W1 metric.
No contraction of probability laws is assumed.

For `μ_n = step^[n] μ_0`, `historyKernel` evaluates the original transition
`transition μ_n` at the last state in the full sampled history. Native
Ionescu–Tulcea constructs `trajectoryMeasure μ_0` on the entire countable path
space. Its proved full-history prefix/next-state composition identity uses
exactly this original kernel. Native prefix consistency derives the marginal
recurrence and proves that every actual time-`n` coordinate law is exactly `μ_n`.
Thus the population law used in the original update is the law of the actual
sampled state. Neither a trajectory nor marginal consistency is an input.

## Constructed stationary law and convergence

If `a+b < 1`, the proved W1 completeness and native Banach theorem construct
`stationary`, with a derived finite first moment. It is the unique P1 solution
of the original nonlinear equation

`lawUpdate μ = μ.toProbabilityMeasure`.

Actual nonlinear law iterates satisfy

`W1(μ_n,stationary) ≤ (a+b)^n W1(μ_0,stationary)`.

The same estimate holds for the actual sampled coordinate laws of the
constructed infinite path. These native probabilities also converge weakly to
the constructed stationary law. Completeness, a stationary probability and its
moment are conclusions of the earlier foundations and the original update data.

## Independent checks and provenance

[The regression](../../OptimizationDynamicsTest/Probability/McKeanVlasov.lean) uses the real
update `(x + mean(current law))/4 + ξ`, with noise equal to one. The existing
easy Kantorovich–Rubinstein bound and integrability derived from the input
first moment prove both original sensitivity bounds, `a=b=1/4`.

At the same state, Gaussian populations with different means induce different
actual transition rows. An original `N(m,1)` gives the actual first sampled law
`N(m/2+1,1/16)`. From `δ_0`, the actual second sampled law is `δ_(3/2)`;
freezing the initial population gives the separately checked next row `δ_(5/4)`.
The original equation independently identifies the constructed stationary law
as `δ_2`, and actual Gaussian-started sampled laws converge natively weakly to it
on the noncompact real line. A second original update, `F μ (x,ξ)=mean(μ)`,
has combined sensitivity one and two checked distinct stationary Dirac laws,
so strict contraction cannot be removed from the uniqueness claim.

The five headlines are folklore. The original data constructor and seventeen
construction and theorem contracts are pinned. The proof reuses the repository's
actual W1 metric and completeness, attained original transport plans, random-map
kernels and coupling composition. Native Ionescu–Tulcea supplies the extension
engine. The sampled marginal proof adapts the already integrated fixed-kernel
argument to the original time-varying law-dependent kernels. Native Banach and
the existing weakly continuous probability projection supply convergence.
No new probability-extension, fixed-point or stochastic-calculus engine is built.
The pinned mathlib revision remains `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Exact remaining scope

Entry 20.02 advances from Open to Partial for these discrete globally Lipschitz
law-dependent dynamics. Entries 20.01 and 20.03 gain actual probability-state
and law-dependent transition evidence. These probabilities have mass one; the
older discounted finite-game occupancies still have mass `1/(1-discount)`.

Continuous-time McKean–Vlasov SDEs and PDEs, weaker or local sensitivities,
controlled equilibria and optimization, interacting finite-agent laws,
propagation of chaos, Lions derivatives and common-noise conditional population
laws remain in the [P2 plan](P2_FORMALIZATION.md). A nonlinear stationary law
alone is not a mean-field game equilibrium or a social optimum.
