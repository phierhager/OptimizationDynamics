# Nagumo tangency for constructed flows

For a globally Lipschitz field on a proper real normed space, a closed set is
forward invariant under the actual constructed global flow exactly when the field
belongs to its native positive contingent cone at every feasible point.
`ODE.globalLipschitzFlow_nagumo_iff` states this equivalence for the existing
`ODE.globalLipschitzFlow`, `IsForwardInvariant`, and `posTangentConeAt` objects.
The latter is mathlib's abbreviation for `tangentConeAt ℝ≥0`.

The [Nagumo module](../../OptimizationDynamics/Foundations/Analysis/ODE/Nagumo.lean)
reuses the existing [tangent-cone calculus](../../OptimizationDynamics/Foundations/Analysis/Calculus/TangentCone.lean)
and [global flow construction](ODE_FLOWS.md). The field's original Lipschitz bound
constructs the flow before invariance is proved; no trajectory or invariance
certificate is supplied. Sets need not be convex, bounded, or have nonempty
interior. The empty set is included.

The sufficiency proof takes a nearest feasible point to the orbit at each time,
uses a positive-step tangent sequence there, and controls the distance defect by
the original Lipschitz constant. A scalar lower-right Dini comparison applied to
the exponentially weighted distance prevents departure. Properness supplies the
nearest feasible points. `ODE.le_of_lower_dini_nonpos` exposes the reusable scalar
comparison, and `ODE.nagumo_viability` applies it to arbitrary classical curves
on finite intervals without constructing another flow engine.

Necessity uses the actual orbit's right derivative and the existing secant-limit
tangent criterion. `ODE.globalLipschitzFlow_tangent_of_forwardInvariant` needs
only a real Banach space: it requires neither closedness nor properness of the
set. The underlying curve lemma needs no completeness. At interior points the
native cone is the entire space, so for a closed set the tangent condition can
be checked solely on its frontier. `ODE.globalLipschitzFlow_nagumo_frontier_iff`
provides this boundary-only version of the exact criterion.

The [regressions](../../OptimizationDynamicsTest/Dynamics/Nagumo.lean) preserve the disconnected,
nonconvex domain `[0,π] ∪ {-π}` for the nonlinear sine field and show the actual
orbit from `π/2` is nonstationary. Translation preserves the closed positive
half-line forward but escapes backward. The same translation is tangent at every
point of `(-1,1)` and nevertheless exits it, guarding the closedness hypothesis.

The [audit](../UPSTREAM_COMPATIBILITY.md) records the selected source and reused native
APIs. General differential-inclusion viability, local field hypotheses, and
infinite-dimensional sufficiency beyond proper spaces require further results.
The source's operator-exponential, backward-Euler and matrix equivalences are not
claimed here. Toolchain and dependency pins are unchanged.
