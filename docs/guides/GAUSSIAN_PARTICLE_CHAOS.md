# Gaussian mean-feedback particles and quantitative chaos

The [model](../../OptimizationDynamics/Dynamics/MeanField/GaussianParticles.lean)
constructs the original interacting finite-particle kernel and its native infinite
Markov trajectory. The [convergence results](../../OptimizationDynamics/Convergence/MeanField/GaussianParticles.lean)
bound the original transport error and prove fixed-coordinate propagation of chaos.

For a finite nonempty index set `I`, let `N = card I`, `m : ℝ` and `s,b : ℝ≥0`.
The original update is

```text
Xᵢ(n+1) = b (average X(n) − m) + ζᵢ(n+1),
average x = (1/N) ∑ᵢ xᵢ,
ζ(n+1) ∼ N(m,s²)^I independently of the current population.
```

The prescribed initial particle law is `N(m,s²)^I`. The finite average is proved
to equal the integral of the identity against the existing native self-inclusive
empirical probability. Each original particle transition coordinate is exactly
the original law-dependent population row evaluated at that empirical probability.
Real states are unbounded; the Gaussian moment and empirical-mean proofs do not
assume compactness.

The original nonlinear population update uses the current law's own mean:

```text
μ ↦ law(m + b (∫x dμ − m) + ξ),   ξ ∼ N(0,s²).
```

Native Gaussian convolution derives its action on every given Gaussian input and
proves that all its iterates from `μ* = N(m,s²)` equal `μ*`. This is the limiting
population in the chaos theorem. When `s ≠ 0`, the existing
[Gaussian Gibbs identification](GAUSSIAN_GIBBS_SAMPLING.md) also identifies `μ*`
with the normalized Gibbs measure for `(x−m)²/(2s²)` at inverse temperature one.
The particle model itself allows `s = 0`.

## Actual particle laws and dependence

An auxiliary native kernel evolves a common shift `D` and reference vector `Y` by

```text
D′ = b (D + average Y − m),   Y′ ∼ μ*^I,
(D(0),Y(0)) ∼ δ₀ ⊗ μ*^I.
```

The projection `Xᵢ = D + Yᵢ` intertwines this kernel with the original interacting
kernel exactly. Native Ionescu–Tulcea finite-prefix consistency then identifies
the actual original particle marginal at every time:

```text
law(X(n)) = law(D + Y),
(D,Y) ∼ N(0,vₙ) ⊗ μ*^I,
v₀ = 0,   vₙ₊₁ = b²(vₙ + s²/N).
```

The Gaussian law, independence of `D` and `Y`, marginal recurrence and projection
are conclusions. Independence of the interacting particles is never an assumption.
Every actual particle coordinate has law `N(m,s²+vₙ)`, and distinct original
particles have native covariance `vₙ`.

## Quantitative convergence

For `b < 1`, the derived variance satisfies

```text
vₙ ≤ b²s² / (N(1−b²))  for every n.
```

For any injection `e : J ↪ I` from a finite coordinate set, the actual native
coupling bounds the original W1 infimum over all couplings:

```text
W₁(law((Xₑⱼ(n))ⱼ), μ*^J) ≤ sqrt(vₙ)
                         ≤ sqrt(b²s² / (N(1−b²))).
```

The metric is the native finite-product maximum metric. The bound also applies
to the full population via the identity injection. The first inequality holds
for every nonnegative feedback coefficient; the uniform bound requires `b < 1`.
No exact optimal transport cost is asserted.

Fix `k` and take the first `k` coordinates in a population of size `k+N+1`.
For every time schedule `n(N)`, their original W1 error tends to zero and their
native probability laws converge weakly to `μ*^(Fin k)`. The projected measures
all inhabit the same fixed space `Fin k → ℝ`. The result includes `k = 0`.

## Independent checks and remaining scope

The [native regression calculations](../../OptimizationDynamicsTest/Probability/GaussianParticles.lean)
use two particles, `m = 0`, `s = 1` and `b = 1/2`. Their actual first coordinate
variance is `9/8`, distinct-particle covariance is `1/8`, and the next values are
`37/32` and `5/32`. Positive actual covariance proves that the particles become
dependent. The limiting population has variance one. The tests also evaluate an
original transition at a concrete empirical population and the actual nonlinear
population update at a nonstationary Gaussian input.

Zero feedback preserves the independent product exactly at every actual time.
At unit feedback, `vₙ = n s²/N`; with unit scale and time equal to population size,
the actual coordinate law is `N(0,2)` for every population size. It differs from
the intended `N(0,1)` limit, showing why the uniform-time stability condition matters.

This gives partial coverage of propagation of chaos and particle approximation
schemes for scalar discrete empirical-mean feedback, Gaussian noise and the
stationary Gaussian initial population. General state feedback, nonlinear or
controlled interactions, non-Gaussian or nonstationary initial populations,
continuous-time evolution, path-space chaos, empirical-law concentration and
finite-player strategy-deviation guarantees remain. The common shift is a
coupling construction; it supplies no common-noise game result.

These are classical Gaussian mean-feedback and synchronous-coupling arguments.
The contribution is their machine-checked connection to the original native
particle and nonlinear population laws. No mathematical originality, priority,
first formalization or external novelty survey is claimed.
