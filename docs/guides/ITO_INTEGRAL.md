# Constructed predictable square-integrable Brownian integration

[ItoIntegral](../../OptimizationDynamics/Probability/ItoIntegral.lean) constructs a
continuous real linear map from the native predictable `L²` space on a finite
time horizon to `L²` of the original probability. Its inputs are an original
native filtered real Brownian process and a nonnegative horizon. No integral,
variance formula, approximation sequence or density certificate is supplied.

The predictable measure is the restriction of the time–probability product to
the native predictable sigma algebra. The construction starts from original
finite Brownian increment sums, proves the adapted isometry, proves density of
the predictable rectangle span, and extends the actual map continuously. It
includes arbitrary predictable square-integrable integrands and horizon zero.

The resulting operator preserves the actual `L²` norm. On the original indicator
of `(a,b] × F`, where `a ≤ b ≤ T` and `F` is measurable at time `a`, its value is
almost everywhere `1_F (B_b − B_a)`. These original rectangle identities determine
the continuous linear operator uniquely by the proved density theorem.
`predictableIndicator_ae` identifies the public rectangle integrand with its
actual time–event indicator in the native predictable measure.

`wienerItoIntegral` specializes the construction to the original continuous-path
[Wiener probability](BROWNIAN_MOTION.md) and its native natural filtration. No
Brownian certificate is supplied for this specialization. Both the general
filtered construction and the actual Wiener specialization have existence and
uniqueness theorems.

[Regressions](../../OptimizationDynamicsTest/Probability/ItoIntegral.lean) use the actual Wiener
probability. The interval `(1,3]` has integral `W₃ − W₁` with squared `L²` norm
`2`, and the original predictable input has the same computed norm. The event
`W₁ ≤ 0` gives a nonconstant past-dependent integrand whose integral is
`1_{W₁≤0}(W₃ − W₁)` and has mean zero. The zero-horizon construction is also
checked.

[Whole-half-line integration](WIENER_INFINITE_INTEGRAL.md) adds the original
global terminal integral for coefficients with finite total predictable L²
energy, its centered isometry and variance identity, and one continuous
global martingale in the null-augmented original filtration. Its restriction
agrees with the existing continuous integral on every finite horizon. The
noncompact-support coefficient exp(−t) has actual integral variance 1/2.

The proof engine is an attributed port of existing mathematics:

- [formal-mathfin](https://github.com/formal-applied-math/formal-mathfin/tree/61178a4b01dcf27f4da05705c876d2dd6f6ae6c5):
  twelve selected analysis, Gaussian-moment, Wiener-integral, adapted-isometry
  and predictable-completion modules.
- [BrownianMotion fork](https://github.com/raphaelrrcoelho/brownian-motion/tree/5c2a915460b5616089741b52c1d7fe9ed1b37b23):
  four simple-process, predictable and stopped-process support modules. The
  original Brownian construction already integrated in the library is reused.
- [mathlib process proofs](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process):
  indistinguishability and the filtration-completeness section. The integral
  construction itself does not require a complete filtration.

Every selected proof module retains its original author and Apache-2.0 notices,
exact source path and revision, and a modification description. The unused
financial pricing convention module is excluded. Native `Lp`, conditional
expectations, Gaussian laws, measure products and filtration definitions are
reused. The Lean/mathlib v4.34.1 toolchain and all dependency pins are unchanged;
the complete newer projects are not claimed as compatible dependencies.

This establishes the terminal predictable `L²` integral and its isometry and
uniqueness. The [continuous calculus](WIENER_CALCULUS.md) adds a continuous native
martingale version and the bounded-derivative `C²` chain rule, using the same
original terminal operator. [Scalar Lipschitz SDEs](LIPSCHITZ_SDE.md) give strong
solutions on every finite horizon. Local and semimartingale integration remain
further scope. The mathematical construction is known; the contribution is its
checked integration and native interfaces, with no mathematical originality claim.
