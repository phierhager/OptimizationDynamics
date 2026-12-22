# Strong scalar Doob L² bounds

[DoobL2](../../OptimizationDynamics/Foundations/Probability/Martingale/DoobL2.lean)
proves the factor-four maximal inequality for actual nonnegative scalar
submartingales on a finite measure space:

```text
E[(max_{k≤N} f_k)²] ≤ 4 E[f_N²].
```

Every original slice is square-integrable. A pointwise quadratic Abel bound
and conditional-expectation pull-out show that the predictable weighted
increments have nonnegative expectation. Cauchy–Schwarz gives the constant
four. The running maximum's square integrability follows from finite lattice
operations, and all weighted products are proved integrable from L².

An arbitrary finite sequence of observation times has the same terminal
bound, even when presented out of order. The proof sorts its finite image
and includes the terminal time.

On a compact separable linearly ordered time space, almost surely continuous
paths give an actual path supremum. A dense sequence and measurable
`limUnder` identify that supremum almost surely. Fatou derives its L²
membership and the same factor-four bound. For a scalar martingale,
the supremum is over absolute values. Neither filtration completeness
nor right continuity is assumed.

[WienerMaximal](../../OptimizationDynamics/Probability/WienerMaximal.lean)
applies the theorem to the actual original Wiener integral:

```text
E[(sup_{t≤T} |∫₀ᵗ φ_s dW_s|)²] ≤ 4 ‖φ‖².
```

The probability, natural filtration, predictable L² class and continuous
integral are the existing constructed objects. Supremum measurability and
integrability are conclusions. The zero horizon is included.

The [regressions](../../OptimizationDynamicsTest/Probability/WienerMaximal.lean) prove
square integrability and bound 72 for the actual maximum of `|3(W_t−W_0)|`
over `[0,2]`, and bound eight for the integral with the unbounded past
coefficient `W_1` on `(1,3]`. They also identify the actual zero-horizon
maximum as zero.

[Whole-time Ville bounds](GLOBAL_WIENER_ATTRACTION.md) separately control
actual future crossing events without a greatest time index, and give
almost-sure attraction from vanishing means of continuous nonnegative
supermartingales.

These are classical inequalities; no mathematical originality is claimed.
The finite sorted-index reduction retains its upstream attribution.
The strong L² proof is supplied here independently of the unfinished
general-Lᵖ maximal statements excluded by the
[compatibility audit](../UPSTREAM_COMPATIBILITY.md). General Lᵖ exponents,
vector-valued maximal bounds and merely right-continuous paths remain
outside these results.
