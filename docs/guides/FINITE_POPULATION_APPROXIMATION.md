# Native finite-population mean-field approximation

[FinitePopulation](../../OptimizationDynamics/Game/MeanField/FinitePopulation.lean)
constructs a static finite-player stochastic game from original continuous
costs on a nonempty compact metric Borel state space `X`. The state/action space
can be infinite. Every native probability on `X` is an admissible mixed strategy.

For a nonempty finite player set `I`, write `N = card I`. A pure profile
`a : I → X` has the actual native empirical probability

\[
 m_a=\frac1N\sum_{j\in I}\delta_{a_j}.
\]

Its total mass is proved to be one; its native integrals are actual finite
averages, and the empirical-probability map is weakly continuous. The original
pure loss and its mixed extension are

\[
 \ell_i(a)=V(a_i)+\int k(a_i,y)\,dm_a(y)
          =V(a_i)+\frac1N\sum_j k(a_i,a_j),\qquad
 J_i(\pi)=\int\ell_i(a)\,d\bigotimes_j\pi_j(a).
\]

Here `V : C(X, ℝ)` and `k : C(X × X, ℝ)` are arbitrary original continuous signed
costs. The empirical measure **includes the player itself**. The native product
measure has the original coordinate marginals and independent distinct pairs;
native marginal integration and Fubini derive the payoff identities. The mixed
extension uses the existing `Game` and `Game.IsApproxNashEquilibrium` definitions.
All cost integrability follows from the original compact continuous data.

## Constructed mean-field law and original finite-player deviations

The [general native kernel VI](GENERAL_MEASURE_VARIATIONAL_INEQUALITIES.md)
constructs a probability `μ` with

\[
 F_\mu(x)=V(x)+\int k(x,y)\,d\mu(y),\qquad
 \int F_\mu\,d\mu\le\int F_\mu\,d\nu
 \quad\text{for every native probability }\nu.
\]

The same constructed law works for **every** positive population size. Under a
unilateral native mixed deviation `ν` from the homogeneous profile `μ^I`, the
original finite-player loss is exactly

\[
 J_i(\nu,\mu_{-i})=
 \int F_\mu\,d\nu+\frac1N C_k(\mu,\nu),\qquad
 C_k(\mu,\nu)=\int\left[k(x,x)-\int k(x,y)\,d\mu(y)\right]d\nu(x).
\]

This identity is derived from the actual product-law integrals. The diagonal
term uses a single original coordinate; each off-diagonal term uses the actual
independent pair law. No payoff-comparison or equilibrium certificate is assumed.

The original kernel norm gives `abs(C_k(μ,ν)) ≤ 2‖k‖` for all native `μ,ν`.
The VI comparison therefore proves the original game inequality

\[
 J_i(\mu^I)\le J_i(\nu,\mu_{-i})+\frac{4\|k\|_\infty}{N}.
\]

The error tends to zero as `N → ∞`. Existence needs no symmetry, monotonicity,
convexity, potential representation or Lipschitz constant for the original costs.
The deviation is an independently sampled mixed action chosen before observing
opponents' actions; correlated or observation-dependent deviations are separate.

## Actual empirical-law approximation

For every original continuous observable `f`, under the actual native law
`P_N = μ^I`, native coordinate integration and native independent-sum variance give

\[
 \mathbb E_{P_N}\!\left[\int f\,dm_a\right]=\int f\,d\mu,\qquad
 \mathbb E_{P_N}\!\left[\left(\int f\,dm_a-\int f\,d\mu\right)^2\right]
 =\frac{\operatorname{Var}_\mu(f)}N\le\frac{\|f\|_\infty^2}N.
\]

Native Chebyshev then proves, for every original `ε > 0`,

\[
 P_N\!\left(\left|\int f\,dm_a-\int f\,d\mu\right|\ge\varepsilon\right)
 \le\frac{\|f\|_\infty^2}{N\varepsilon^2},
\]

and the actual native event probabilities tend to zero for `I = Fin (n+1)`.
The sample spaces vary with population size. The formal limit concerns these
actual probability values; it does not assume a common sampling space or claim
an unsupported fixed-space almost-sure convergence theorem.

## Independent calculations

[The native regression](../../OptimizationDynamicsTest/Game/FinitePopulation.lean) uses
`X = Fin 2`, `V = 0`, and the original kernel matrix

\[
 k=\begin{pmatrix}2&0\\0&1\end{pmatrix}.
\]

The explicitly defined native law has masses `1/3` and `2/3`; its frozen field
is exactly `2/3` at both states, proving the original native VI. Direct native
atomic integrals compute the self-corrections `2/3` for `μ` and `1/3` for the
pure deviation to state `1`. Consequently the actual losses are

| Population | Homogeneous mixed loss | Pure-deviation loss | Improvement |
| --- | --- | --- | --- |
| Arbitrary `N > 0` | `2/3 + 2/(3N)` | `2/3 + 1/(3N)` | `1/(3N) > 0` |
| `N = 2` | `1` | `5/6` | `1/6` |
| `N = 3` | `8/9` | `7/9` | `1/9` |

Thus these profiles satisfy the proved approximate-Nash theorem and are **not**
exact Nash. This detects an erroneous omission of the self-interaction term.
The state-`0` indicator has native variance `2/9`, so its actual empirical mean
squared error is exactly `2/(9N)`; its original deviation probabilities tend to
zero. A separate zero-kernel case has an actual exact Nash profile.

## Coverage and provenance

Entries 20.18 and 20.19 are **Partial** at this static, one-period, pairwise
empirical-interaction scope. The proof constructs both the original finite-agent
stochastic model and its original mixed unilateral-deviation bounds. The native
mean-field law is a static kernel-VI solution, rather than a discounted occupancy
being treated as a one-time population marginal.

Dynamic and controlled finite-player systems, continuous-time SDE/PDE games,
nonlinear population costs requiring concentration and a continuity modulus,
common noise, interacting-particle evolution, uniform metric concentration and
stronger empirical convergence remain. Independent static action profiles give
no propagation-of-chaos or interacting-particle coverage for 20.04 or 23.21.

The results formalize classical mean-field approximation, independent-sample
variance and Chebyshev arguments, reusing the existing native kernel VI,
probability products, independence, integration and game definitions. All new
proofs have folklore provenance and conservative literature-formalization
assessments. No mathematical originality, priority, first formalization,
external novelty survey, independent human review or inferred authorship is claimed.
