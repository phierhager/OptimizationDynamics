# Generator Lyapunov criteria on the original Wiener probability

[WienerLyapunov](../../OptimizationDynamics/Probability/WienerLyapunov.lean)
starts from the actual [scalar Lipschitz solution](LIPSCHITZ_SDE.md), its
original coefficients and a real `C²` function `V` with bounded first and
second derivatives. It derives the identity

```text
E[V(X_min(T,τ))] = V(x₀) + E[∫₀^min(T,τ) L V(X_s) ds]
L V(x) = V'(x)b(x) + ½ V''(x)σ(x)²
```

for every finite-valued native stopping time `τ` in the original coordinate
filtration. Both stopped quantities are proved integrable. The proof stops
the original predictable `L²` coefficients, retains the diffusion-square
correction, and uses the original Itô formula and centered stopped integral.
The random prefix may depend on the original Wiener path and may exceed `T`.

If `L V ≤ 0`, event-dependent two-valued stopping times derive all conditional
expectation inequalities: `V(X_t)` is a native supermartingale on the entire
finite horizon. Nonnegativity then gives the maximal bound

```text
P*(∃ t ≤ T, a ≤ V(X_t)) ≤ V(x₀)/a,    a > 0.
```

Here `P*` denotes outer probability, so no measurability assertion is hidden
in the uncountable crossing event. The
[continuous Ville proof](../../OptimizationDynamics/Foundations/Probability/Martingale/ContinuousVille.lean)
first sorts finite collections of observation times, applies the original
discrete Ville theorem, and passes to countable observations by continuity
from below. Almost sure path continuity reduces strict crossings to a dense
sequence. A limit of lower thresholds gives the closed-threshold bound. The
argument needs neither completeness nor right-continuity of the filtration.

If `V(0)=0` and `V` has a positive lower level outside every ball, continuity
at the origin converts this bound into stability in probability. For every
positive state tolerance `ε` and probability tolerance `η`, one radius `δ>0`
works for all finite horizons: every `|x₀|<δ` and every finite `T` construct
an original solution with exit outer probability at most `η`. The theorem
constructs these solutions from the raw globally Lipschitz coefficients;
the caller supplies no solution, supermartingale or expectation certificate.

[MultiplicativeStability](../../OptimizationDynamics/Probability/MultiplicativeStability.lean)
proves the hypotheses explicitly for

```text
dX = -a X dt + c X dW,    c² ≤ 2a,
V(x) = x²/(1+x²),
V'(x) = 2x/(1+x²)²,
V''(x) = (2-6x²)/(1+x²)³.
```

The derivative bounds are `|V'|≤1` and `|V''|≤6`. The generator is

```text
L V(x) = x²[(c²-2a)-(2a+3c²)x²]/(1+x²)³ ≤ 0.
```

Outside `|x|≥ε>0`, the positive lower level is `ε²/(1+ε²)`. Thus the raw
damping and noise parameters construct the original solution and the explicit
whole-path exit bound `V(x₀)/V(ε)`. This is a sufficient damping regime;
no sharp multiplicative-noise stability threshold is claimed.

[Regressions](../../OptimizationDynamicsTest/Probability/WienerLyapunov.lean) construct the
nonzero unbounded diffusion `σ(x)=x` with initial value `1/10`, and bound its
unit-ball exit outer probability before time `7` by `2/101`. They cover the
boundary `c²=2a`, both signs of the noise, zero initial value, a radius chosen
before an arbitrary finite horizon, and a path-dependent stopping decision
using the original coordinate `W₁`. A zero-damping example has a positive
generator near the origin, checking the role of the damping condition.

The contribution is a checked formalization of classical generator Lyapunov
and maximal-inequality arguments on the constructed original Wiener calculus.
The finite sorted-index reduction is attributed to the exact BrownianMotion
source already used by the calculus; the stochastic integration and SDE proof
engine is the attributed MathFin integration described in
[the calculus guide](WIENER_CALCULUS.md). No mathematical originality or
exhaustive external literature search is claimed. The results concern scalar,
autonomous, globally Lipschitz coefficients, deterministic initial values,
bounded-derivative Lyapunov functions and finite horizons. The
[global construction](GLOBAL_WIENER_SDE.md) assembles one original scalar
Lipschitz solution and proves its entire-future crossing bound and stability
in probability. Asymptotic attraction, local coefficients, multidimensional
diffusions and general derivative growth remain further scope.
