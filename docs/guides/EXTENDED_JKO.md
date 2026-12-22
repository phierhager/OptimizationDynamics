# Actual extended-energy potential JKO minimizers

[ExtendedJKO](../../OptimizationDynamics/Dynamics/OptimalTransport/ExtendedJKO.lean)
constructs an actual unique JKO minimizer on the entire original second-moment
probability measure domain over separable real Hilbert states. The original real
potential is continuous, nonnegative and convex. No potential growth bound or
finite energy of the original input is assumed. The timestep is positive.

## An actual extended objective

`extendedPotentialEnergy V μ` is exactly `∫⁻ ofReal(V x) dμ`, including infinity.
For any nonnegative extended measure energy `E`, the new objective is

`extendedJKOObjective τ E μ ν = E ν + ofReal(1/(2*τ)) * wassersteinTwoCost ν μ`.

`IsExtendedJKOStep` minimizes this objective over exactly the original
`secondMomentProbabilities o` set. Infinite-energy competitors remain in that
set and retain their actual infinite objective value. The generic predicate also
has the original-input comparison giving extended energy dissipation. This
interface alone is not an existence result; the following construction supplies
an actual optimizer from original potential data.

## Finite output and attained optimality

The existing [potential-step constructor](POTENTIAL_JKO.md) pushes the input
probability through the already proved Hilbert point-prox map. Its probability,
measurability and finite second moment are already derived. Comparison of the
original point prox objective to the fixed moment basepoint proves

`V(Pτ x) ≤ V(o) + dist x o ^ 2 / (2*τ)`.

This bound is integrable under every original P2 input. It proves finite actual
potential energy at the constructed output, even when the input energy is
infinite. The proof uses no global upper bound on the original potential.

The earlier original-real JKO comparison is factored into a reusable
finite-competitor inequality. Output integrability and this comparison are
proved once in
[Potential](../../OptimizationDynamics/Dynamics/OptimalTransport/Potential.lean).
The original quadratic-growth results retain their exact statements and reuse
this stronger proof. The actual anchored W2 geometry also gives the constructed
step's discrete EVI on the original finite-potential domain, without an
input-energy condition.

For an arbitrary original feasible competitor, infinite potential energy makes
the extended comparison immediate. Finite potential energy derives actual
Bochner integrability, so the proved finite-competitor comparison applies.
Derived finite transport costs identify its real objective with the actual
extended objective. The native proximal push-forward therefore attains the
extended minimum over all original measures; no optimizer or interpolation
certificate is supplied.

Any competing minimizer has finite energy because its objective is bounded by
the constructed finite objective. Only after deriving that finiteness does the
existing anchored discrete EVI apply. Its objective comparison forces zero W2
separation. `existsUnique_extended_jko_potential` ranges over original measures,
including every feasible probability rather than an assumed finite-energy subset.

## Exact compatibility and an infinite-energy regression

A pinned equivalence identifies the new extended predicate with the old all-real
JKO predicate when an original quadratic bound ensures finite potential
integrals at every original competitor. This hypothesis remains essential for
that equivalence. The original real JKO API is preserved.

[ExtendedPotential](../../OptimizationDynamicsTest/Game/ExtendedPotential.lean) maps the
native geometric probability with parameter `7/8` by `n ↦ 2^n`. Weighted second
moments have geometric ratio `1/2` and are integrable; weighted fourth moments
have ratio `2` and are not integrable. Thus the actual input is a probability
with finite second moment and infinite quartic energy.

For the original quartic potential, the test proves the actual constructed
extended step has finite energy, is unique over original measures, and differs
from that input. Its discrete EVI holds against every finite-energy competitor.
The nonintegrable input's real Bochner integral is separately proved zero. The
old all-real predicate consequently accepts the unchanged input as a minimizer;
the actual extended objective rejects it. A quadratic-potential regression checks
the valid agreement of the two APIs. This guards replacing infinity by a real
default or silently removing the original growth hypothesis.

The two standard headlines use `@[folklore]` with reviewed titles; they and
twelve supporting contracts are pinned. The proof reuses the existing point
prox construction, original quadratic coupling infimum, Polish optimal plans,
actual W2 metric and anchored discrete EVI. The geometric test uses mathlib's
existing native distribution and weighted-integrability theorem at the pinned
revision. No new mathematical axiom or `sorry` is introduced.

## Remaining scope

Entries 23.12 and 23.13 remain Partial. The functional is an actual extended
potential integral, while the point potential remains finite, continuous,
nonnegative and convex. Proper lower-semicontinuous point potentials with hard
domains, signed energies, entropy, interactions and nonconvex JKO existence need
further energy-specific work. [Compact JKO](COMPACT_JKO.md) separately
constructs minimizers for arbitrary weakly lower-semicontinuous nonnegative
extended functionals on compact metric states, including nonconvex hard
functional constraints and infinite input energies. [Coercive JKO](COERCIVE_JKO.md)
extends generic nonnegative energy existence to noncompact states with weakly
compact finite energy sublevels. [W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md)
is proved separately. Continuum limits, diffusion and Fokker–Planck
identification remain in the [P2 plan](P2_FORMALIZATION.md).
