# Original Wiener integration on the whole half-line

[WienerInfiniteIntegral](../../OptimizationDynamics/Probability/WienerInfiniteIntegral.lean)
constructs a single continuous integral process for original predictable data
with finite total `L²` energy on `[0,∞)`. The domain is the native `Lp` space
for the full time–Wiener product trimmed to the original predictable sigma
algebra. It includes coefficients with noncompact time support.

The actual global terminal integral is the dense completion of original
predictable simple-process increment sums. It preserves the original `L²`
norm, is centered, and has variance equal to the full predictable energy.
The original process value at each time is its conditional expectation:

```text
I∞(φ) = ∫₀^∞ φ_s dW_s,
I_t(φ) = E[I∞(φ) | F_t].
```

Restriction of the original coefficient to `[0,T]` gives precisely the
existing finite-horizon integral at each `t≤T`. The horizon-consistency proof
first clamps the original simple-process time intervals and then passes to
all globally square-integrable coefficients by density and continuity.

The finite continuous versions agree on their overlaps outside a common null
set. Their gluing constructs one process `M` with continuous paths at every
sample point on the whole half-line. It is a genuine global martingale in the
**null-augmented original coordinate filtration**: measurable Wiener-null
sets are adjoined at each time. No right-continuous augmentation is imposed.
For each finite `T`, the global process and the existing continuous
finite-horizon integral agree simultaneously for every `t≤T` almost surely.
Any almost surely continuous version of the same original L2 process agrees
with `M` simultaneously at all times almost surely.

The null augmentation is stated explicitly in the public theorem. The
terminal integral, original predictable domain, conditional projections and
finite-horizon consistency all retain the original Wiener probability and
original coefficients.

`predictableTimeL2Infinite` constructs the actual full predictable class of a
continuous deterministic coefficient from its original time `L²` condition.
[Regressions](../../OptimizationDynamicsTest/Probability/WienerInfiniteIntegral.lean) derive
this condition for `g(t)=exp(-t)`, which is strictly positive at every time.
They compute

```text
E[I∞(g)] = 0,
Var[I∞(g)] = ∫₀^∞ exp(-2t) dt = 1/2,
```

and construct one continuous global martingale with every finite-horizon
restriction. No terminal random variable, variance or coherence certificate
is supplied.

The exact attributed proof engine is
[formal-mathfin at 61178a4](https://github.com/formal-applied-math/formal-mathfin/tree/61178a4b01dcf27f4da05705c876d2dd6f6ae6c5):
the already integrated global predictable completion and conditional L2
process, together with the horizon-consistency and global gluing proofs in
`ItoIntegralProcessL2Infinite.lean` and
`ItoIntegralProcessLocalMartingaleInfinite.lean`. The two added ports retain
Raphael Coelho's original author and Apache-2.0 notices, exact source paths
and revision. The existing native dense-time indistinguishability proof is
reused. All Lean and dependency pins are unchanged.

This is an integration of known stochastic calculus, without a mathematical
originality claim or an external literature search. Finite **total** `L²`
energy is required. General locally square-integrable integrands, general
local martingales and semimartingales, and local Itô formulas remain further
scope. [Global scalar Lipschitz SDEs](GLOBAL_WIENER_SDE.md) use the derived
coherence to assemble one original solution with local energy on every finite
horizon, without imposing finite total energy on its coefficients.
