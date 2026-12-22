# Original Wiener expectations and weak diffusion laws

[WienerExpectations](../../OptimizationDynamics/Probability/WienerExpectations.lean)
derives expectations for the [constructed original Wiener calculus](WIENER_CALCULUS.md).
The original predictable `L²` stochastic integral is integrable and centered.
The proved Itô formula and its constructed nonlinear integrand give integrability
of the nonlinear drift correction and the terminal test-function value.
Product-measure integrability gives the time–probability Fubini interchange.

For the actual process `X = x₀ + ∫ β ds + ∫ γ dW` and bounded first and second
derivatives of a `C²` real function `f`, the resulting Dynkin identity is

```text
E[f(X_u)] = f(x₀) + ∫₀ᵘ E[f'(X_s) β_s + ½ f''(X_s) γ_s²] ds.
```

The identity holds at every `u ≤ T` of one fixed horizon-`T` process. The
integrands are the original predictable `L²` classes. The function `f` itself
may be unbounded, as in the linear-moment example.

[WienerStopping](../../OptimizationDynamics/Probability/WienerStopping.lean)
constructs the stopped predictable class `1_{s≤τ} φ` from a native finite-valued
stopping time in the original Wiener filtration. Its continuous integral is
the original continuous integral evaluated at `min(t,τ)`, simultaneously for
every `t ≤ T` on one full-measure set. Stopping both original coefficients
stops the actual drift-plus-integral process as well. The integral at
`min(T,τ)` is integrable and centered, with integrability derived from the
stopped `L²` class. Deterministic stops give the same-horizon prefix Dynkin
formula, including the diffusion-square correction.

[WienerForwardEquation](../../OptimizationDynamics/Probability/WienerForwardEquation.lean)
starts from original scalar autonomous globally Lipschitz coefficients `b, σ`,
a deterministic initial value and any finite nonnegative horizon. The existing
[strong-solution construction](LIPSCHITZ_SDE.md) gives an actual predictable
process `X`; its original one-time laws are

```text
μ_t = map (X_t) WienerMeasure.
```

Predictability proves that these are measurable pushforwards. They have mass
one throughout the horizon, and `μ₀ = δ_x₀`. The public generator is

```text
L f(x) = f'(x) b(x) + ½ f''(x) σ(x)².
```

For every test function with native first and second derivative proofs,
continuous second derivative and global bounds on both derivatives, the
constructed laws satisfy

```text
∫ f(x) dμ_u(x) = f(x₀) + ∫₀ᵘ ∫ L f(x) dμ_s(x) ds,   0 ≤ u ≤ T.
```

`IsScalarDiffusionForwardLaw` retains the integrability needed for this weak
forward equation: the generator is integrable under `μ_s` at almost every time,
its absolute mean is integrable in time, and each tested marginal moment is
integrable at every prefix. These properties are derived from the original
coefficients and the actual solution's predictable `L²` data. Neither a law,
solution, approximation nor moment estimate is supplied. The coefficients may
be unbounded. Pathwise uniqueness also makes these marginals independent of
the choice of strong-solution representative in the stated class.

[Regression proofs](../../OptimizationDynamicsTest/Probability/WienerForwardEquation.lean)
compute mean `13` at time `4` for drift `2`, volatility `3`, initial value `5`
and horizon `7`. Zero coefficients identify the constructed laws as Dirac
measures at every time. The unbounded diffusion `σ(x)=x` with drift `−2x`
gives the cosine generator `2x sin(x) − ½x² cos(x)`, with its actual-law
absolute mean integrable in time. A stopping decision from the original
event `W₁ ≤ 0` either stops at `1` or continues to `3`; the actual stopped
integral is proved integrable and centered.

The proof derives these classical consequences from the exact attributed
[formal-mathfin calculus](https://github.com/formal-applied-math/formal-mathfin/tree/61178a4b01dcf27f4da05705c876d2dd6f6ae6c5/MathFin/Probability/Brownian/Ito/Filtered):
the Itô chain rule, original integral centering, stopped-integrand identities
and arbitrary-horizon Picard solution. The selected source proofs and their
original author and license notices are unchanged. The root Lean/mathlib
v4.34.1 toolchain and all dependency revisions are retained. The contribution
is formal integration and derived original-law interfaces; mathematical
originality and an exhaustive external literature search are not claimed.

The stated test class gives the scalar finite-horizon integral weak forward
equation. [Global original laws](GLOBAL_WIENER_SDE.md) now construct one
whole-time strong solution and one actual pushforward family satisfying every
finite restriction, with all local integrability clauses retained. The actual
mean is checked as 3+2t at every time for nonzero constant drift and diffusion.
General initial probabilities, time-dependent or multidimensional coefficients,
density and strong-PDE regularity, and uniqueness among arbitrary weak
forward-equation solutions remain further scope.
