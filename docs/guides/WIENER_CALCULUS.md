# Constructed continuous Wiener integration and Ito's formula

[WienerItoProcess](../../OptimizationDynamics/Probability/WienerItoProcess.lean)
constructs the continuous version of the original predictable `L²` integral on
the actual continuous-path [Wiener probability](BROWNIAN_MOTION.md).
For each finite nonnegative horizon `T` and original predictable `L²` integrand,
the resulting process is predictable and almost surely continuous on `[0,T]`.
It is a native martingale in the original natural filtration indexed by `Iic T`.
No process, law, martingale, approximation sequence or continuity certificate
is supplied.

Every time slice agrees almost everywhere with the actual original prefix
integral. At the terminal time this is the existing unique
[terminal operator](ITO_INTEGRAL.md). An original rectangle `(a,b] × F` integrates
up to time `t` to

```text
1_F (W_(min(b,t)) - W_(min(a,t))).
```

The event `F` is measurable at time `a`, and `a ≤ b ≤ T`. Continuity and agreement
of every original time slice give uniqueness up to indistinguishability on the
whole finite horizon. This is an almost sure simultaneous path identity; it
does not assert equality of versions at every point of the probability space.
The zero integrand gives the zero continuous process simultaneously at all
times within the horizon.

[ItoFormula](../../OptimizationDynamics/Probability/ItoFormula.lean) uses actual
predictable `L²` drift and diffusion integrands `β, γ` to construct

```text
X_t = x₀ + ∫₀ᵗ β_s ds + ∫₀ᵗ γ_s dW_s.
```

For `f ∈ C²(ℝ)` with uniformly bounded first and second derivatives, the theorem
constructs the predictable `L²` class `Γ = f'(X)γ` and proves

```text
f(X_T) - f(x₀) = I_T(Γ) + ∫₀ᵀ (f'(X_s)β_s + ½ f''(X_s)γ_s²) ds   a.s.
```

The derivative hypotheses use native `HasDerivAt` and continuity of `f''`.
The original integrands may be random, time-dependent and unbounded in `L²`.
No supplied nonlinear integrand, approximation or chain-rule conclusion occurs
in the hypotheses. The source proves approximation and dominated convergence,
and its natural-filtration terminal operator is an abbreviation of the same
filtered integral already integrated in the library. Horizon zero is included.

[Regressions](../../OptimizationDynamicsTest/Probability/WienerCalculus.lean) use an original
past event `W₁ ≤ 0` to gate the increment up to the intermediate time `2`, and
derive the continuous integral's conditional mean zero at time `1`. The
nonlinear sine rule has its negative half-variance correction for the actual
random predictable integrand. The same file checks scalar SDE consequences
described in the [SDE guide](LIPSCHITZ_SDE.md).

The attributed proof closure uses exact source revisions:

- [formal-mathfin](https://github.com/formal-applied-math/formal-mathfin/tree/61178a4b01dcf27f4da05705c876d2dd6f6ae6c5/MathFin/Probability):
  predictable completion, continuous integral versions, quadratic variation,
  adapted stochastic integration, Ito formulas and scalar Lipschitz SDE proofs.
- [BrownianMotion support](https://github.com/raphaelrrcoelho/brownian-motion/tree/5c2a915460b5616089741b52c1d7fe9ed1b37b23/BrownianMotion):
  selected proved stopping-time, adaptation, sampling and maximal-inequality
  results. The continuity construction uses the proved weak maximal inequality.
- [mathlib process support](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process):
  missing limit-process preservation and stopping-time congruence proofs. The
  pinned native limit-process definition and existing measurable/Lp facts remain.

Eight unfinished upstream statements and their dependent limit results are
excluded: two stronger maximal `Lᵖ` bounds, submartingale stopped-value uniform
integrability, three uniformly integrable martingale limit/conditional
identities, submartingale stability and general continuous-time submartingale
sampling. They are not assumptions of the selected results. The initial
selected mathematical closure was separately compiled and semantically audited:
3130 declarations in 130 modules use only the standard axioms. The constructed
Wiener interfaces were audited as well.

Original author and Apache-2.0 notices, exact source paths and revisions, and
modification descriptions are retained. The unused pricing-convention module
is excluded. The root Lean/mathlib v4.34.1 toolchain and dependency commits are
unchanged; no whole-project compatibility claim is made for the newer sources.
The work integrates known mathematics and existing proofs. No mathematical
originality or external literature search is claimed.

[Expectations and forward laws](WIENER_FORWARD_EQUATION.md) derive the original
integral's centering, native stopping identities and Dynkin formulas at every
prefix of a fixed horizon. The actual scalar Lipschitz solution laws satisfy a
normalized weak forward equation, with the required generator integrability
derived from the original data.

[Whole-half-line integration](WIENER_INFINITE_INTEGRAL.md) constructs one
continuous global integral martingale for coefficients with finite total
predictable L² energy. It agrees with every finite-horizon continuous integral
and uses the explicitly stated null-augmented original filtration. The
original exponential coefficient exp(−t) has centered terminal integral with
variance 1/2, checked from its actual full-time energy.

[Global scalar Lipschitz solutions](GLOBAL_WIENER_SDE.md) use the derived
integral coherence to construct one original whole-time SDE process, global
pathwise uniqueness, infinite-horizon Lyapunov stability and one actual marginal
family satisfying every local weak forward equation. General Ito formulas
without these derivative bounds, locally square-integrable integrands and
semimartingale integration remain further scope.
