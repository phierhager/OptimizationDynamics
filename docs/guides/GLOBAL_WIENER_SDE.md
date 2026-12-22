# One original Wiener SDE solution on the whole time axis

[GlobalWienerSDE](../../OptimizationDynamics/Probability/GlobalWienerSDE.lean)
constructs one process `X` from real autonomous globally Lipschitz coefficients
and a deterministic initial value. It is predictable in the original Wiener
coordinate filtration and almost surely continuous on the whole half-line.

`IsGlobalWienerSDESolution b σ x₀ X` means that every finite `T` has an original
predictable `L²` class `H_T` representing `σ(X)` there, and the same `X` satisfies

```text
X_t = x₀ + ∫₀ᵗ b(X_s) ds + ∫₀ᵗ H_T(s) dW_s,    t ≤ T.
```

The process `X` occurs outside the horizon quantifier. Its energy is required
locally on every finite horizon. No finite total energy is imposed on `X`, its
drift or its diffusion over the whole half-line.

The construction extends each original finite diffusion integrand by zero.
[Global integral coherence](WIENER_INFINITE_INTEGRAL.md) proves equality of the
actual continuous integrals on overlaps, deriving restriction of the native
SDE equations. Finite pathwise uniqueness then makes the constructed horizon
solutions agree. At time `t`, deterministic countable selection from the
solution with horizon `ceil(t)+1` preserves predictability in the **original
unaugmented filtration**. On one full-measure set, the selected path agrees
with every original horizon path on its entire interval. This gives global
almost sure continuity and all original equations for one `X`. Finite
uniqueness on countably many exhausting horizons gives global indistinguishability.

The filtration and continuity scope are explicit. The separate full-energy
integral theorem's everywhere-continuous version uses null augmentation; this
SDE construction uses deterministic predictable selection and almost sure
path continuity in the original filtration.

[GlobalWienerLyapunov](../../OptimizationDynamics/Probability/GlobalWienerLyapunov.lean)
applies the [generator criterion](WIENER_LYAPUNOV.md) to this same `X` at every
finite horizon. Continuity from below over their crossing events gives

```text
P*(∃ t ≥ 0, a ≤ V(X_t)) ≤ V(x₀)/a,    a > 0,
```

for nonnegative `C²` functions with bounded first two derivatives and original
generator `L V≤0`. Here `P*` is outer probability. If `V(0)=0` and `V` has
positive lower levels outside every ball, the raw data construct infinite-
horizon stability in probability: positive state and probability tolerances
give an initial radius whose admissible initial states each have one global
solution with the prescribed bound on their entire future exit event.

For `dX=-aX dt+cX dW`, the proved function `V(x)=x²/(1+x²)` gives the whole-time
exit bound `V(x₀)/V(ε)` from `c²≤2a`. This is a sufficient stability regime.
[Full-time almost-sure attraction](GLOBAL_WIENER_ATTRACTION.md) is now derived
for the same original global process when `c²<2a`, together with actual
mean-square decay. [Nonlinear quadratic dissipativity](WIENER_DISSIPATIVE.md)
also gives actual exponential moment bounds and almost-sure attraction
from raw globally Lipschitz coefficients, including nonsmooth coefficients.
A sharp almost-sure threshold is outside these results.

[Regressions](../../OptimizationDynamicsTest/Probability/GlobalWienerSDE.lean) construct the
original nonzero unbounded multiplicative diffusion from initial state `1/10`
and bound its unit-ball exit outer probability over all future times by
`2/101`. They cover equality damping, negative noise, zero initial state and
an initial radius for one full-time path. Constant drift `2` and zero diffusion
identify the actual globally unbounded path `X_t=3+2t` almost surely at every
time, checking the local energy scope.

[GlobalWienerForwardEquation](../../OptimizationDynamics/Probability/GlobalWienerForwardEquation.lean)
gives one actual marginal family `μ_t=map(X_t) WienerMeasure` on the whole
half-line. Every finite restriction satisfies the normalized integral weak
forward equation, retaining almost-every-time generator integrability,
locally time-integrable absolute generator mean and integrable tested moments.
Global pathwise uniqueness gives equality of these strong-solution marginal
families. A nonzero constant drift and diffusion regression derives the actual
mean `3+2t` at every time from one constructed original family. Uniqueness
among arbitrary weak forward-equation solutions is outside this statement.

These are classical global existence, uniqueness and Lyapunov arguments,
integrated through the exact attributed finite-horizon MathFin proof, original
Wiener calculus and derived horizon coherence. Sources and author notices are
recorded in the [finite SDE](LIPSCHITZ_SDE.md) and [calculus](WIENER_CALCULUS.md)
guides. No mathematical originality or external literature search is claimed.
Time-dependent, multidimensional or local coefficients, general initial laws,
broader weak-solution classes, general Lyapunov derivative growth and attraction
beyond the proved quadratic dissipativity regime remain further scope.
