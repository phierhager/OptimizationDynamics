# Original native real Gaussian Brenier transport

[GaussianBrenier](../../OptimizationDynamics/Game/Transport/GaussianBrenier.lean)
constructs a convex-gradient transport between two **given** native Gaussian
probabilities on the real line. The input consists of original means `m₁,m₂`,
a positive source standard deviation `s`, and a nonnegative target standard
deviation `t`:

\[
 \mu=\mathcal N(m_1,s^2),\qquad \nu=\mathcal N(m_2,t^2),\qquad s>0,\quad t\ge0.
\]

The target is supplied through these original Gaussian parameters. An identity
`ν = T#μ`, a transport map, potential, optimizer, cost bound or optimality
equation is not assumed. All native competing couplings remain in the original
`ProbabilityTheory.IsCoupling` quantifier. They need not be jointly Gaussian,
affine graph laws or absolutely continuous joint laws.

## Constructed map, convex potential and original target

Set

\[
 r=\frac ts,\quad b=m_2-rm_1,\qquad T(x)=rx+b,\qquad
 \Phi(x)=\frac r2 x^2+bx.
\]

Native Gaussian affine mapping derives `μ.map T = ν`. The original nonzero
source variance derives `μ ≪ volume`; it is not an absolute-continuity certificate
supplied by the caller. The original map is continuous. Nonnegative `r` proves
convexity of the actual potential on the entire real line. Native `HasDerivAt`
and **native `HasGradientAt`** prove `∇Φ(x) = T(x)` at every real point.

The actual graph measure `(x ↦ (x,T(x)))#μ` is a native coupling of the two given
endpoints. The construction includes `t = 0`, when the target is the original
Dirac law at `m₂`, the map is constant, and the convex potential is linear.

## Every original native coupling and the exact cost gap

Native Gaussian square-integrability and the original marginal identities derive
square-integrability of both coordinates of every original coupling `π`.
Consequently all actual quadratic costs, signed dual potentials and graph
defects used in the proof are integrable. No finite-cost assumption is added.

For `t > 0`, define

\[
 A(x)=(1-r)x^2-2bx,\qquad
 B(y)=(1-r^{-1})y^2+2br^{-1}y-b^2r^{-1}.
\]

A proved pointwise identity gives

\[
 (x-y)^2=A(x)+B(y)+r^{-1}(y-T(x))^2.
\]

Actual native marginal integration, using the original Gaussian means and
variances, therefore gives, for **every** original native coupling,

\[
 \int(x-y)^2\,d\pi
 =D+\frac st\int(y-T(x))^2\,d\pi,\qquad
 D=(m_1-m_2)^2+(s-t)^2.
\]

The graph defect is nonnegative and vanishes on the constructed graph law.
This proves original global transport optimality. Equality makes the actual
nonnegative defect zero almost everywhere. Native mapping of the original first
marginal then identifies the **whole joint law** with the constructed graph law.
This is uniqueness among all original native couplings.

At `t = 0`, the original target marginal forces `y = m₂` almost everywhere.
The same native graph-law identification gives optimality and uniqueness without
dividing by `t`. The general conclusions cover this boundary case.

## The original extended transport objective

The proof retains the existing objective

\[
 \operatorname{wassersteinTwoCost}(\mu,\nu)
 =\inf_{\pi:\,\operatorname{IsCoupling}(\pi,\mu,\nu)}
    \int d(x,y)^2\,d\pi.
\]

It is the original extended nonnegative integral and the original infimum over
all native measure couplings. Derived integrability identifies each such
integral with the actual finite nonnegative real integral. Thus the original
extended cost is exactly `ENNReal.ofReal D`, and the constructed graph attains it.
`D` is the **squared** Wasserstein value.

The original-data Brenier theorem constructs a continuous map and convex
potential, their native gradient identity, source absolute continuity, the
actual given target push-forward and **native Monge and Kantorovich attainment**.
It also characterizes every original coupling attaining the infimum. A separate
native theorem constructs the unique original optimal joint law. Every original
measurable map with the given target and optimal quadratic cost agrees with the
constructed convex gradient almost everywhere under the original source law.

## Independent native calculations

[The regression](../../OptimizationDynamicsTest/Probability/GaussianBrenier.lean) starts with
the given native source `N(1,4)` and target `N(-2,9)`.

| Actual native coupling | Map or construction | Actual quadratic cost |
| --- | --- | --- |
| Convex-gradient graph | `T(x) = 3x/2 − 7/2` | `10` |
| Reflected graph with the same given target | `S(x) = −3x/2 − 1/2` | `34` |
| Independent product of the original endpoints | `μ.prod ν` | `22` |

Native affine mapping verifies both graph marginals. Direct graph integration
and native Fubini compute the costs. The reflected and independent competitors
have strict excess costs `24` and `12`. They distinguish optimality from merely
having the right Gaussian target or original marginals.

The actual Brenier constructor is forced to return the independently computed
positive map almost everywhere. The original zero-variance target at `5` has
cost `20` and forces the returned map to be `5` almost everywhere. Conversely,
a Dirac source cannot be mapped by a measurable function to a nondegenerate
Gaussian target: native singleton masses contradict the proposed push-forward.
This guards the nondegenerate-source hypothesis.

## Coverage and provenance

Entry 23.05 is **Partial** at the original real Gaussian source/target scope,
including a degenerate target. This is a noncompact, nonatomic native source
case with actual convex-gradient construction, original transport attainment,
and full-coupling and almost-everywhere map uniqueness. General absolutely
continuous source laws, arbitrary target laws, higher-dimensional Gaussian
matrix transport and the general multidimensional Brenier theorem remain.

The development reuses native Gaussian distributions, moments and affine
mapping; native integration and `Lp`; the existing coupling and quadratic
transport definitions; and native real gradient calculus. It formalizes known
Gaussian Brenier and quadratic dual-gap arguments. All new proofs have folklore
provenance and conservative literature-formalization assessments. No mathematical
originality, priority, first formalization, external novelty survey, independent
human review or inferred authorship is claimed.
