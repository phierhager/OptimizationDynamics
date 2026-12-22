# Constructed maximal-monotone contraction semigroups

For a maximal-monotone graph `A` on a real Hilbert space, the existing
[implicit-Euler engine](../../OptimizationDynamics/Dynamics/MonotoneFlow/ImplicitEuler.lean)
constructs the actual evolution `hA.mildEvolution t p` for initial states in the
closure of the graph domain. Its nonlinear exponential formula, contraction,
restart law, strong continuity and independence of the vanishing mesh are proved
from the original graph data. A trajectory or resolvent is not supplied.

[Semigroup](../../OptimizationDynamics/Dynamics/MonotoneFlow/Semigroup.lean) strengthens
this construction with an error bound uniform in elapsed time. If `v ∈ A(p)`,
`h > 0` and `0 ≤ t ≤ T`, then the actual resolvent iteration satisfies

`‖J_h^[floor(t/h)] p - S(t,p)‖² ≤ ‖v‖² (h² + T h)`.

The existing Kobayashi comparison against the constructed limit supplies the
estimate. The shared time-mesh lemmas bound the fractional cell and elapsed
mesh time. No new mesh or curve representation is introduced.

`hA.implicit_euler_uniform_convergence` proves uniform convergence of these
piecewise constant Euler paths on every bounded forward time interval for any
positive step sequence tending to zero. The initial state may lie in the
closure of the graph domain. Approximation by a graph-domain point, together
with spatial contraction of both the discrete and continuous evolutions,
extends the uniform convergence to that whole closure.

`hA.continuous_mildEvolution_joint` proves joint continuity in nonnegative time
and initial state. The actual evolution is then bundled as

`hA.mildSemiflow : Flow NNReal (closure A.domain)`.

This uses the standard mathlib flow type, subtype topology and subtype metric.
The native identity and composition laws are the already proved initial and
restart laws. Every time map is a contraction. The
[integral-solution module](../../OptimizationDynamics/Dynamics/MonotoneFlow/Integral.lean)
also proves the graph-tested integral equation from closure-domain points and
native local absolute continuity and a.e. strong inclusion from graph-domain
points, on arbitrary real Hilbert spaces.

The [regressions](../../OptimizationDynamicsTest/VI/MonotoneSemigroup.lean) use the
normal cone of `[0,∞)` plus a constant drift. They identify the actual resolvent
as `max(z-h,0)` and the actual evolution as `max(p-t,0)`. The constructed native
semiflow merges distinct initial states at a positive time, so its time maps
need not be injective. Uniform Euler convergence includes the time at which a
path reaches the constraint and stops.

This is the Hilbert-space maximal-monotone case of nonlinear contraction
semigroup generation. General accretive operators on Banach spaces and their
broader Crandall–Liggett theory remain further scope.
