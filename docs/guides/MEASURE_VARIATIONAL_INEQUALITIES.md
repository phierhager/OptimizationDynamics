# Native compact probability variational inequalities

Import `OptimizationDynamics.Game.Transport.MeasureVI`. The original data are a
nonempty compact Hausdorff state space `X` with its Borel measurable structure,
a continuous real potential `V`, and finitely many continuous real features
`φⱼ`. The state space can be infinite. The original objective and first variation
are actual native integrals:

\[
m_j(\mu)=\int\phi_j\,d\mu,\qquad
E(\mu)=\int V\,d\mu+\tfrac12\sum_jm_j(\mu)^2,\qquad
F_\mu(x)=V(x)+\sum_jm_j(\mu)\phi_j(x).
\]

`IsSolution V φ μ` is the original measure-valued variational inequality

\[
\int F_\mu\,d\mu\leq\int F_\mu\,d\nu
\qquad\text{for every native probability }\nu\text{ on }X.
\]

Every continuous function is proved integrable at every original probability.
Native weak continuity and native compactness of the probability space construct
a global minimum. Neither an optimizer nor a VI, gap or finite-support certificate
is supplied. Competitors range over the entire original native probability space.

| Declaration | Proved scope |
| --- | --- |
| `continuous_energy` | Native weak continuity of the actual original moment energy. |
| `mixture`, `integral_mixture` | Actual native probability mixtures and their affine continuous-function integrals; probability mass and integrability are derived. The constructor needs no topology. |
| `energy_mixture` | Exact quadratic expansion along the actual original native mixture, with `Fμ` as its linear variation. |
| `energy_gap` | Original energy difference equals the native VI pairing plus half the squared feature-moment difference. |
| `isSolution_iff_minimum` | The original native VI is equivalent to global minimum energy against every native competitor. Necessity follows from actual feasible mixture variations. |
| `exists_solution` | Original continuous data construct an actual native probability satisfying both the VI and all original global comparisons. |
| `isSolution_iff_pointwise`, `firstVariation_ae_eq` | The VI is equivalent to `Fμ(x) ≥ ∫Fμ dμ` for every original state. Equality holds almost everywhere under the solution law. Native Dirac competitors and a derived zero integral supply the result. |
| `monotonicity_identity`, `firstVariation_monotone` | The actual native pairing of the first-variation difference with the probability difference is the nonnegative squared feature-moment difference. |
| `moments_unique` | Every two original VI solutions have equal feature expectations. |

The exact gap and monotonicity identities are

\[
E(\nu)-E(\mu)=\int F_\mu\,d\nu-\int F_\mu\,d\mu
 +\tfrac12\sum_j(m_j(\nu)-m_j(\mu))^2,
\]

\[
\int(F_\nu-F_\mu)\,d\nu-\int(F_\nu-F_\mu)\,d\mu
=\sum_j(m_j(\nu)-m_j(\mu))^2.
\]

The [independent interval calculations](../../OptimizationDynamicsTest/Probability/MeasureVI.lean)
take the entire original state interval `[-1,1]` and feature `φ(x)=x`. For `V=0`,
the VI is proved equivalent to zero mean for every native probability. The native
Dirac law at zero and the equal mixture of endpoint Diracs are distinct solutions;
their different second moments are calculated. The endpoint Dirac at one fails
the VI. Thus uniqueness of feature moments does not give full-law uniqueness.

For the nonconstant original potential `V(x)=-x²`, the endpoint mixture satisfies
the VI against every native probability and has independently calculated energy
`-1`. The Dirac at zero fails this problem. Applying the original-data existence
theorem constructs a native solution with derived mean zero and energy `-1`.
Convexity here concerns native measure mixtures; no convexity of the state
potential is required.

All twelve public proofs retain folklore provenance. The assessed contributions
are the checked native problem, original-data construction, exact mixture and gap
identities, quantified scope and independent continuous-state calculations. No
mathematical originality, priority, first-formalization or external novelty-survey
claim is made. Permanent IDs follow the [result registry](../RESULT_REGISTRY.md).

Entry 23.11 is Checked at the
[general compact-state continuous-field scope](GENERAL_MEASURE_VARIATIONAL_INEQUALITIES.md),
which constructs arbitrary native field VIs and
strict measure-monotonicity full-law uniqueness. This guide retains the original
moment-energy special case. Further measure constraints, noncompact states,
unbounded or nonsmooth energies and quantitative algorithms remain. No displacement-convexity,
Wasserstein-gradient-flow, PDE or mean-field-learning conclusion is inferred.
