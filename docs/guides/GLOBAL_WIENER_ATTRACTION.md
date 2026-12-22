# Almost-sure attraction on the original full time axis

[GlobalWienerAttraction](../../OptimizationDynamics/Probability/GlobalWienerAttraction.lean)
constructs one original global solution of

```text
dX_t = −a X_t dt + c X_t dW_t,    X_0 = x₀,
```

from real parameters satisfying `c² < 2a` and any deterministic real initial
state. The same process has almost surely continuous paths, converges almost
surely to zero as continuous nonnegative time tends to infinity, and converges
to zero in mean square. Its actual second moment at every time is
`x₀² exp((c²−2a)t)`, and every actual time slice is genuinely square-integrable.
The probability, natural filtration, stochastic integral and original global
solution equation are the existing constructed objects.

The module also derives whole-time continuity and a native Lyapunov
supermartingale directly from every original global solution and the existing
bounded-derivative C² generator criterion. Compatible finite-horizon native
supermartingale inequalities give the actual conditional expectations on the
full original filtration.

[ContinuousVilleInfinite](../../OptimizationDynamics/Foundations/Probability/Martingale/ContinuousVilleInfinite.lean)
proves reusable scalar supermartingale results on finite measure spaces. Each
finite observation set is restricted to its actual maximum, so the original
time order needs a least element and no greatest element. Dense observations
and almost surely continuous paths give the closed-threshold outer-measure
bound. For nonnegative real time this gives, for every original time `s` and
positive `r`,

```text
μ*(∃ t ≥ s, r ≤ f_t) ≤ (∫ f_s dμ)/r.
```

If the actual expectations tend to zero, this bound shows that paths almost
surely tend to zero over all future continuous times. Neither completeness nor
right continuity of the filtration is assumed. The proof uses countably many
positive thresholds and future-time crossing events.

For the original linear SDE, the proved bounded function `V(x)=x²/(1+x²)` has
nonpositive generator under `c²≤2a`. The strict inequality gives actual second-
moment decay. Since `0≤V(x)≤x²`, its actual means tend to zero. The general
supermartingale result and the positive lower levels of `V` outside every ball
then give almost-sure attraction of the actual original process. No supplied
path limit or vanishing-expectation certificate is an assumption of the SDE
theorem.

The [regressions](../../OptimizationDynamicsTest/Probability/GlobalWienerAttraction.lean)
check the entire-future crossing estimate from time three for the random
continuous supermartingale `exp(−t) W_1²`, whose initial observable is unbounded.
They derive its full-time almost-sure limit from its actual expectations, and
construct attracting original SDEs with nonzero diffusion, negative initial
state and negative diffusion coefficient.

[Nonlinear dissipative dynamics](WIENER_DISSIPATIVE.md) extend this actual
original attraction construction to globally Lipschitz coefficients satisfying
`b(0)=0` and `2x b(x)+σ(x)²≤−κx²` with `κ>0`. Actual exponential second
moments and the bounded rational Lyapunov generator are derived from these
raw data, including coefficients nondifferentiable at zero.

These are classical maximal and stochastic Lyapunov arguments; no mathematical
originality is claimed. The finite sorted-index reduction retains its exact
upstream attribution. The mean-square damping condition is sufficient for the
almost-sure conclusion. A sharp almost-sure linear threshold, the boundary
regime, local or time-dependent coefficients, multidimensional systems and
general Lyapunov derivative growth remain outside these attraction results.
