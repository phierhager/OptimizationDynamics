# Actual nonlinear dissipative Wiener dynamics

[WienerDissipative](../../OptimizationDynamics/Probability/WienerDissipative.lean)
constructs one original global scalar strong solution from autonomous globally
Lipschitz drift `b`, diffusion `σ`, deterministic initial state `x₀`, and

```text
b(0) = 0,
2x b(x) + σ(x)² ≤ −κ x²    for every real x,    κ > 0.
```

The same actual original process has almost surely continuous paths, genuine
L² slices at every time, original global pathwise uniqueness, and

```text
E[X_t²] ≤ x₀² exp(−κt)    for every t ≥ 0,
E[X_t²] → 0,
X_t → 0 almost surely as continuous time t → ∞.
```

Every statement uses the constructed original Wiener probability, natural
filtration, stochastic integral and original solution equation. Coefficient
differentiability is unnecessary. The raw quadratic inequality also forces
the diffusion to vanish at zero. The finite and global second-moment bound
interfaces allow any real `κ`; positive `κ` gives the attraction conclusions.

[WienerEulerDissipative](../../OptimizationDynamics/Probability/WienerEulerDissipative.lean)
first derives the actual original Euler moments. If `L_b` is the original
drift's Lipschitz constant, every nonnegative mesh has

```text
E[Z_N²] ≤ x₀² (1 − κh + L_b²h²)^N.
```

The geometric factor is proved nonnegative from the same pointwise raw data:
the one-step inequality at state one bounds a sum of nonnegative terms.
Original adapted Brownian increment centering and isometry give the actual
one-step recurrence. Raw Lipschitz composition and increment independence
derive every state, coefficient and product integrability obligation.
A positive fixed step with `L_b²h < κ` gives actual Euler mean-square decay.
This is a sufficient step condition.

On a finite horizon, the [actual original Euler strong limit](WIENER_EULER_CONVERGENCE.md)
and [native L² transfer](../../OptimizationDynamics/Foundations/MeasureTheory/Integral/MeanSquareLimits.lean)
pass the raw Euler second-moment bounds to the actual original SDE solution.
A proved perturbed-binomial limit identifies `exp(−κt)`. The actual bound is
then valid at every time of the same original global process.

The bounded function `V(x)=x²/(1+x²)` has the generator identity

```text
L V(x) = ((2x b(x)+σ(x)²)(1+x²) − 4σ(x)²x²)/(1+x²)³.
```

The raw dissipativity inequality makes it nonpositive. The existing native
whole-time Lyapunov criterion gives an actual original supermartingale.
Since `0≤V(x)≤x²`, the derived actual second moments force its actual means
to vanish. The [proved full-time tail criterion](GLOBAL_WIENER_ATTRACTION.md)
and positive levels outside every ball give almost-sure attraction of the
same original state process. No unbounded-function Itô formula, supplied
moment estimate, moment equation or path-limit certificate is assumed.

The [regressions](../../OptimizationDynamicsTest/Systems/WienerDissipative.lean) use
`b(x)=−2x−|x|` and `σ(x)=|x|`. Both original coefficients are proved
nondifferentiable at zero. Their raw quadratic inequality has `κ=1` and
`L_b=3`, giving actual `E[X_t²]≤x₀²exp(−t)` and almost-sure continuous-time
attraction for any deterministic real initial value. The original Euler
mesh `h=1/18` has the checked geometric bound `x₀²(35/36)^N` and actual
mean-square decay.

These are classical dissipativity and Lyapunov arguments; no mathematical
originality is claimed. Original Brownian increment, finite strong-solution
and bounded-derivative Itô components retain their exact attribution.
Local, time-dependent or multidimensional coefficients, general initial
laws, additive forcing, broader Lyapunov growth and sharp almost-sure
stability regimes remain outside these results.
