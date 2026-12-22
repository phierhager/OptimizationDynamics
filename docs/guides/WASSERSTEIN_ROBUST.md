# Attained finite Wasserstein robust optimization

Import `OptimizationDynamics.Game.Transport.Robust` for optimization over every
native probability in a finite metric space's original Wasserstein-1 ball.
The main theorem constructs an attaining law and dual pair from the source
probability, an arbitrary real payoff and a finite radius `ρ ≥ 0`.

The primal and dual problems are

\[
\max_{\nu\in\mathcal P(X),\;W_1(\mu,\nu)\le\rho}\int f\,d\nu
=
\min_{\lambda\ge0,\;v(x)\ge f(y)-\lambda d(x,y)}
\left(\lambda\rho+\int v\,d\mu\right).
\]

Both extrema are attained. The constructed potential also attains each finite
row maximum: for every `x`, some `y` satisfies
`v(x) = f(y) - λ * dist x y`. Complementary slackness uses the actual native
Wasserstein cost, rather than the cost of an arbitrarily supplied plan.

| Declaration | Machine-checked content |
| --- | --- |
| `Transport.weightMeasure_atomWeights` | Native singleton masses reconstruct every finite measure on a finite measurable discrete space through the existing weighted Dirac construction. |
| `Transport.isCoupling_atomWeights` | Every original native finite coupling gives an original nonnegative real coupling matrix with the actual marginal masses. |
| `Transport.wassersteinOneEDist_eq_finite_cost` | The original infimum over all native probability couplings equals the existing attained finite transport value. Zero source and target atoms are allowed. |
| `Transport.wasserstein_robust_weak_duality` | Every law in the original native ball is bounded by every nonnegative multiplier and feasible pointwise potential. |
| `Transport.exists_wasserstein_robust_primal_dual` | Constructs the native worst-case law, exact finite row-max potential and minimizing multiplier; proves both global comparisons, value equality and native complementary slackness. |

The native optimization theorems require `Finite X`, a metric, a measurable space
with measurable singletons, and an original native probability measure. They
take no enumeration, positive-support, optimizer, dual-feasibility, supplied
Lipschitz-bound or strictly positive-radius certificate. Native integrability
and all required finite coupling feasibility are derived.

The proof first identifies both directions of the existing native/matrix
coupling bridge. A nonnegative plan with fixed first marginal and free second
marginal lies in a compact convex polytope. Finite payoff data derive a global
Lipschitz constant `L`. The existing attained Sion theorem constructs a saddle
point with multiplier in `[0, L + 1]`. Any over-budget plan can be mixed with
the original diagonal plan to repair its cost. The derived Lipschitz estimate
makes the truncation exact, including at radius zero. The saddle inequalities
then derive primal feasibility and complementary slackness; finite row maxima
construct the attaining potential. Exact native transport identification
transfers every original competing law into this proof.

The [independent regressions](../../OptimizationDynamicsTest/OptimalControl/FiniteWassersteinDRO.lean)
compute an explicit two-point transport family: moving mass `r` from `0` to `1`
has exact native distance `r`, with both Dirac and nonuniform source cases.
For the Dirac source and radius `1/4`, original-law weak duality bounds every
competitor, an explicit adversary attains payoff `1/4`, and constructed strong
duality is forced to select multiplier `1`. The zero-radius ball is proved to
contain only the original law using the existing native separation theorem.

These are classical finite robust-optimization formalizations with folklore
provenance. The assessed contributions are checked native identification,
attainment, exact hypotheses and independent calculations. No mathematical
originality, priority, first-formalization or external novelty-survey claim is
made. Permanent identities and immutable proof revisions are recorded in the
[result registry](../RESULT_REGISTRY.md); authorship is not inferred from Git or
software metadata.

Roadmap entry 23.23 is Partial. Continuous-state and noncompact ambiguity sets,
unbounded payoff integrability, other Wasserstein orders, statistical coverage,
data-driven radius calibration and numerical algorithms remain separate scope.
