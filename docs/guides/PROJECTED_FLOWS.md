# Constructed projected dynamics

A continuous monotone field `F` and a nonempty closed convex constraint `C`
construct actual forward projected trajectories in arbitrary real Hilbert
spaces. The equation is
`γ′(t) = metricProjection (posTangentConeAt C (γ(t))) (-F(γ(t)))`
almost everywhere in positive time. No global field Lipschitz constant or velocity
growth bound is required. The initial state must belong to `C`.

[ProjectedFlow](../../OptimizationDynamics/Dynamics/ProjectedFlow.lean) combines the
existing maximality theorem for normal cones with the continuous-monotone
perturbation theorem. This derives maximal monotonicity of `N_C + F` from the
original constraint and field data. The existing implicit-Euler limit constructs
the actual trajectory. Its graph domain is proved to be exactly `C`, so native
semigroup domain preservation gives feasibility at every nonnegative time.

The projected equation is derived from the constructed path. Its derivative is
in the native positive contingent cone. A normal reaction paired with the feasible
curve has a scalar local maximum, so the native Fermat theorem gives orthogonality
to velocity. Existing contingent/Clarke cone equality and normal polarity then give
the variational characterization of the tangent-cone metric projection. Neither
normal reactions nor derivative membership are supplied as existence hypotheses.

`OptimizationDynamics.exists_hilbert_projected_dynamical_solution` proves existence from
the original data. The actual `projectedEvolution` API and
`projectedEvolution_hilbert_spec` give the original initial value, feasibility, native absolute continuity on every forward
compact interval, the explicit projected equation a.e., and a forward time-Lipschitz
constant `‖F(p)‖`. `IsProjectedSolution` uses these native curve and geometric objects.

The constructed constrained evolution also has properties on arbitrary real
Hilbert spaces:

- its initial value and feasibility at every nonnegative time;
- the restart law at two nonnegative elapsed times;
- contraction of distances between feasible initial states;
- stationarity of every variational-inequality equilibrium.

The [Hilbert velocity construction](HILBERT_DERIVATIVES.md) supplies the a.e.
derivative needed for the projected equation without finite dimension or target
separability. The earlier finite-dimensional entry points retain their signatures.
Negative-time values of the total curve are outside the forward projected-solution claim.

The [regressions](../../OptimizationDynamicsTest/Dynamics/ProjectedFlow.lean) use `F(x) = x³`
on `[1,2]` and prove that this original field has no global Lipschitz constant.
The actual trajectory from the lower endpoint stays there although `-F(1) ≠ 0`.
The upper endpoint has projected velocity `-8`, and its actual trajectory is
nonstationary. Feasibility, contraction and restart are instantiated for the same
constructed family. The [infinite-dimensional regressions](../../OptimizationDynamicsTest/Core/HilbertRademacher.lean)
identify the actual whole-space identity-field trajectory on `ℓ²(ℕ)` as `exp(-t) • p`.

The [audit](../UPSTREAM_COMPATIBILITY.md) records the existing engines and geometry
reused in this construction. General nonmonotone fields require a further
perturbation construction. Toolchain and dependency pins are unchanged.
