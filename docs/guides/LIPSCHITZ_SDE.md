# Constructed scalar Lipschitz Wiener SDEs

[LipschitzSDE](../../OptimizationDynamics/Probability/LipschitzSDE.lean) constructs
strong solutions of the original scalar autonomous equation

```text
dX_t = b(X_t) dt + σ(X_t) dW_t,   X₀ = x₀,
```

on every finite nonnegative horizon of the constructed original Wiener
probability. The inputs are original globally Lipschitz functions `b, σ : ℝ → ℝ`,
their native Lipschitz bounds, a deterministic initial value and a horizon.
Neither coefficient needs a global bound. No probability law, solution,
integral, convergence estimate or small-horizon certificate is supplied.

The theorem constructs a predictable process `X` in the native predictable `L²`
class and a diffusion integrand `H` in that space. The class `H` represents the
actual function `σ(X)`. On one full-measure set the original integral equation

```text
X_t = x₀ + ∫₀ᵗ b(X_s) ds + M_H(t)
```

holds simultaneously for every `t ≤ T`. Here `M_H` is the actual
[continuous Wiener integral](WIENER_CALCULUS.md), whose terminal value is the
original unique terminal operator. Almost every solution path is continuous on
`[0,T]`; continuity is proved rather than assumed as a solution field.

Any other solution satisfying the stated predictable square-integrability
conditions is indistinguishable from the constructed solution on that horizon.
The theorem compares actual paths and the original coefficients. It includes
zero horizon, zero diffusion and zero coefficient Lipschitz constants. It does
not identify versions at every point outside the full-measure set or constrain
their values beyond the selected horizon.

The engine is the attributed
[formal-mathfin arbitrary-horizon Picard proof](https://github.com/formal-applied-math/formal-mathfin/blob/61178a4b01dcf27f4da05705c876d2dd6f6ae6c5/MathFin/Probability/Brownian/Ito/Filtered/SDEGlobal.lean).
Native predictable `Lp`, the existing constructed integral, band-energy bounds
and factorial contraction of Picard iterates yield existence and uniqueness for
every horizon. The [calculus audit](WIENER_CALCULUS.md) records the exact source
closure, compatibility changes and excluded unfinished statements. The root
toolchain and dependency pins are retained.

[Regressions](../../OptimizationDynamicsTest/Probability/WienerCalculus.lean) construct the
Ornstein–Uhlenbeck equation with drift `−2x`, volatility `3`, initial value `5`
and horizon `7`. For zero drift and diffusion, the constructed solver's own
equation and the actual zero-integrand theorem identify its path as the constant
`x₀`, simultaneously at all times on the horizon.

[Original forward laws](WIENER_FORWARD_EQUATION.md) derive the measurable
pushforward probabilities of this actual solution. They have the Dirac initial
law and satisfy the integral weak forward equation at every time within the
same finite horizon. The original generator's integrability and all tested
marginal moments are derived. Strong-solution pathwise uniqueness also gives
equality of their original marginals throughout the common horizon.

[Generator Lyapunov criteria](WIENER_LYAPUNOV.md) derive stopped Dynkin
identities, a native Lyapunov supermartingale and whole-path maximal bounds
from this actual solution. A bounded-derivative nonnegative Lyapunov function
with positive levels outside balls gives uniform finite-horizon stability in
probability. The multiplicative diffusion example proves all hypotheses from
the raw damping and noise parameters.

[One global solution](GLOBAL_WIENER_SDE.md) assembles a single original process
on the whole half-line. Derived coefficient restriction and continuous-integral
coherence give the actual equation on every finite horizon, with local energy,
original-filtration predictability, almost sure global continuity and global
pathwise uniqueness. The generator criterion gives infinite-horizon stability
and a bound on this same process's entire future exit event.

The contribution is the checked integration of known SDE proofs and their
original-Wiener interfaces. No mathematical originality claim is made. Time-
dependent or local coefficients, multidimensional states and noise, weak
solutions, general initial laws and comparison with broader local solution
classes remain further scope.
