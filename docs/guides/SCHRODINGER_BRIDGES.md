# Constructed finite native Schrödinger bridges

Import `OptimizationDynamics.Game.Transport.Schrodinger` for a full-path entropy
minimizer from original native reference and endpoint probabilities. Paths have
the form `A × I × B`: an initial state, a finite interior history and a final
state. The three spaces are finite and their singletons measurable. The
reference and prescribed endpoint laws have positive singleton masses.

The original problem is

\[
\min_{Q\in\mathcal P(A\times I\times B)}\mathrm{KL}(Q\Vert P),
\qquad (\mathrm{pr}_A)_\#Q=p,\quad (\mathrm{pr}_B)_\#Q=q.
\]

The objective is mathlib's native measure KL divergence. Every original native
competing probability with these push-forwards is included. Competitors may
have zero atoms and need not be Markov. The theorem constructs positive
endpoint factors and the actual measure identity

\[
Q^*=P.\mathrm{withDensity}\bigl((x,i,y)\mapsto a(x)b(y)\bigr).
\]

For every feasible original `Q`, it proves the native identity

\[
\mathrm{KL}(Q\Vert P)=
\mathrm{KL}(Q\Vert Q^*)+\mathrm{KL}(Q^*\Vert P).
\]

The attained cost is finite. Native KL nonnegativity and equality imply global
optimality and uniqueness of the entire path law. Neither an optimizer nor
endpoint factors, a density identity or an entropy-gap certificate is supplied.

| Declaration | Proved scope |
| --- | --- |
| `Transport.klDiv_eq_relativeEntropy` | Native finite probability KL equals the existing real relative entropy of actual singleton masses. Absolute continuity, density and Radon–Nikodym identities are derived. |
| `Schrodinger.hasEndpoints_iff_hasEndpointWeights` | The original native endpoint push-forwards are exactly the finite full-path marginal constraints. |
| `Schrodinger.endpointTilt_interior_ratio` | Positive endpoint reweighting preserves the actual finite conditional interior weights given both endpoints; denominators are proved positive. |
| `Schrodinger.endpoint_tilt_optimality` | An actual positive endpoint density and native endpoint constraints imply native KL Pythagoras, optimality and full-path uniqueness. |
| `Schrodinger.exists_bridge` | Original positive native data construct the probability, endpoint factors, native density identity and all global comparisons. The public theorem needs finiteness rather than a supplied enumeration. |
| `Schrodinger.existsUnique_bridge` | A unique native probability minimizes native KL under the original endpoint constraints. |

The construction uses the actual reference endpoint masses
`M(x,y) = Σᵢ P.real {(x,i,y)}`. Positivity and feasibility are derived. The
existing positive finite scaling theorem constructs factors with the prescribed
marginals. The resulting full-path probability retains the reference interior
weights, and the proved native KL identification transfers the exact finite
log-likelihood calculation to the original measure problem.

## Original Markov references and derived Doob transitions

Import `OptimizationDynamics.Game.Transport.SchrodingerMarkov` for original
positive finite initial probabilities and two positive stochastic transition
families. `markovPathLaw` uses the existing finite PMF/kernel conversion and
native measure/kernel composition products. Its exact original path masses
`μ₀(x) K(x,i) L(i,y)` are proved.

The constructed endpoint factor gives actual backward expectations and rows

\[
g_1(i)=\sum_yL(i,y)b(y),\quad g_0(x)=\sum_iK(x,i)g_1(i),
\qquad K^*(x,i)=\frac{K(x,i)g_1(i)}{g_0(x)},\quad
L^*(i,y)=\frac{L(i,y)b(y)}{g_1(i)}.
\]

All denominators are positive and both rows are proved stochastic.
`exists_markov_bridge` constructs these rows from the original data. Their
actual native composition-product law, started at the prescribed initial
target, is the unique KL minimizer against every feasible original path law.
Markov factorization is a conclusion; the competitor is unrestricted.

The [independent regressions](../../OptimizationDynamicsTest/Transport/SchrodingerBridge.lean)
use initial law `(1/2,1/2)`, original stay/switch probabilities `(3/4,1/4)`,
and targets `(13/24,11/24)` and `(2/3,1/3)`. They compute the new transition rows
`(21/26,5/26)`, `(7/22,15/22)` and `(6/7,1/7)`, `(2/5,3/5)`, and identify the
constructed native optimizer with this independently calculated law. The
interior conditional probability at endpoints `(0,0)` is `9/10` before and
after reweighting. A positive feasible non-Markov perturbation preserves the
entire endpoint joint law but strictly increases native KL. A feasible law
with zero interior atoms still has finite native KL.

These are classical finite entropy-projection and Doob-transform
formalizations with folklore provenance. The assessed contributions are the
native identifications, original-data constructions, precise hypotheses and
independent path calculations. No mathematical originality, priority,
first-formalization or external novelty-survey claim is made. Permanent IDs and
immutable proof revisions follow the [result registry](../RESULT_REGISTRY.md).

Entry 23.22 is Partial. General measurable or infinite path spaces, zero-support
reference or endpoint laws, continuous-time diffusion bridges, general
multi-step Markov presentations and bridge-algorithm convergence remain
separate scope. No Itô or diffusion construction is asserted.
