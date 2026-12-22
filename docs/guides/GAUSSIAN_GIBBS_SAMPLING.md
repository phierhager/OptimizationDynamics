# Native Gaussian Gibbs sampling with actual target-law error

[The original model](../../OptimizationDynamics/Dynamics/Sampling/GaussianGibbs.lean)
and its [sampling guarantees](../../OptimizationDynamics/Convergence/Sampling/GaussianGibbs.lean)
start from original parameters `m : ℝ`, positive `s : ℝ≥0`, a coefficient
`0 ≤ q < 1`, and a deterministic initial state `x₀ : ℝ`. The given point
potential, at inverse temperature one, is

\[
 U(x)=\frac{(x-m)^2}{2s^2}.
\]

The intended target is the Boltzmann measure of this original potential with
Lebesgue reference measure. No normalizer, invariant law, marginal law,
Gaussianity, moment, coupling or sampling-error certificate is supplied.

## Computed normalization and identified target

Native Gaussian integration derives integrability of `exp(-U)` and computes
its actual integral:

\[
 Z=\int_{\mathbb R}e^{-U(x)}\,dx=\sqrt{2\pi s^2}>0.
\]

The original normalized measure is defined using the native density
`ENNReal.ofReal (Z⁻¹ * exp(-U(x)))`. Pointwise density comparison proves

\[
 \mu_*=Z^{-1}e^{-U(x)}\,dx=\mathcal N(m,s^2).
\]

This identifies the prescribed potential's target, rather than choosing an
unspecified invariant probability. The mass-one proof is derived. At `s = 0`,
the library's real division convention makes this normalized density zero;
that measure is not a probability. The positive-scale hypothesis is retained.

## Original fresh-noise kernel and sampled paths

The actual update samples fresh native Gaussian noise:

\[
 X_{n+1}=m+q(X_n-m)+\xi_{n+1},\qquad
 \xi_{n+1}\sim\mathcal N(0,s^2(1-q^2)).
\]

`Kernel.randomMap` constructs the original transition, whose actual row at `x`
is `N(m+q(x-m), s²(1-q²))`. Original kernel composition is a product-measure
pushforward; native affine mapping and Gaussian convolution derive its action
on Gaussian inputs and its preservation of the identified Gibbs law.

The existing native Ionescu–Tulcea construction gives the actual infinite path
law from `δ_x₀`. Its finite-prefix consistency and the computed Gaussian
transition give, at **every** natural time,

\[
 \mu_n=\operatorname{Law}(X_n)
 =\mathcal N\!\left(m+q^n(x_0-m),\;s^2(1-q^{2n})\right).
\]

The laws are those of the original sampled coordinates. A comparison sequence
of Gaussian measures or a recurrence certificate is not an input. The formula
includes time zero, when the original law is the prescribed Dirac probability.

## Exact original Wasserstein error and geometric bound

The proof reuses the existing native real Gaussian Brenier theorem. Its
objective is the original extended quadratic cost, with the infimum over
**every** native coupling of the actual sampled law and original Gibbs target.
No Gaussian-joint-law, affine-coupling or finite-cost restriction is added.

Symmetry permits using the nondegenerate target as the Brenier source, so the
calculation also covers the degenerate sampled law at time zero. The exact
squared Wasserstein error is

\[
 \operatorname{wassersteinTwoCost}(\mu_n,\mu_*)
 =\operatorname{ofReal}\!\left(
 q^{2n}(x_0-m)^2+s^2\bigl(1-\sqrt{1-q^{2n}}\bigr)^2\right).
\]

The proved inequality `(1-sqrt(1-u))² ≤ u` for `u ∈ [0,1]` therefore gives

\[
 \operatorname{wassersteinTwoCost}(\mu_n,\mu_*)
 \le\operatorname{ofReal}\!\left(q^{2n}\bigl((x_0-m)^2+s^2\bigr)\right).
\]

This bounds the **squared** W2 error. Strict `q < 1` gives vanishing original
quadratic transport cost. The existing W1–W2 comparison and native weak bridge
then prove convergence of the actual sampled native probabilities to the
potential-defined Gibbs probability. The finite-time formula and bound also
hold at `q = 1`, where they assert no decay.

## Independent calculations and boundary cases

[Regressions](../../OptimizationDynamicsTest/Probability/GaussianGibbsSampling.lean) use the
given potential `(x-2)²/2`, target `N(2,1)`, coefficient `1/2`, noise variance
`3/4`, and initial state `4`.

| Actual sampled time | Native mean | Native variance |
| --- | --- | --- |
| `0` | `4` | `0` |
| `1` | `3` | `3/4` |
| `2` | `5/2` | `15/16` |
| `3` | `9/4` | `63/64` |

The actual first-law mean and variance are checked by native integration.
Its original squared W2 cost is `1+(1-sqrt(3)/2)²`, strictly greater than `1`
and bounded above by `5/4`. The first law differs from the original target.

At `q = 0`, every original starting point samples the target exactly after one
step. At `q = 1`, the target remains invariant while the point-started actual
laws retain their initial Dirac measure at every time. Invariance alone does
not supply convergence. A separate valid kernel with coefficient `1/2` and
noise variance `1` sends the intended `N(0,1)` target to `N(0,5/4)`, proving
failure of invariance under incorrect calibration.

## Coverage and provenance

Research entry 23.20 is **Partial** at the real quadratic Gibbs and calibrated
Gaussian autoregressive scope, from every deterministic original start. This
is a nonasymptotic error to an identified target law. General nonquadratic or
higher-dimensional targets, broader initial laws, other sampling schemes and
empirical-average concentration remain.

The proof reuses native Gaussian densities, affine maps and convolution;
existing original kernel and trajectory constructions; native Gaussian
Brenier optimality; and existing W1/W2 and weak-convergence bridges. It
formalizes classical Gaussian normalization and autoregressive sampling
identities. Mathematical originality, an exhaustive external literature
survey, priority and human novelty review are not claimed.

This development does not construct a continuous-time Langevin diffusion,
prove continuous-time Gibbs invariance, or compare Euler sampling against a
constructed continuous-time invariant law. Entries 23.18 and 23.19 remain open.
