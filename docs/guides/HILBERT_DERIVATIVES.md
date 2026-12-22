# Integral velocities of Hilbert-valued Lipschitz curves

A Lipschitz curve from the real line to an arbitrary real Hilbert space has an
actual integrable velocity on every finite interval. Its integral represents the
original curve at every time, and its native derivative exists almost everywhere.
Neither finite dimension nor separability of the target is assumed.

[HilbertRademacher](../../OptimizationDynamics/Foundations/Analysis/Calculus/HilbertRademacher.lean)
constructs the velocity before proving differentiability. The moving quotients
`h⁻¹ • (γ(s+h) - γ(s))` have the original Lipschitz norm bound. On a finite
interval they form a bounded sequence in the native Hilbert-valued `L²` space.
The existing weak subsequence theorem supplies a limit. Native indicator-function
inner products test every subinterval integral, while a translation identity and
the ordinary FTC for the continuous curve identify its strong limit. These tests
prove the actual integral representation at every time.

`LipschitzWith.exists_integral_velocity_hilbert` exposes this construction.
`LipschitzWith.hilbert_rademacher` applies the native Bochner differentiation
theorem to that representation. Finite-interval and half-line versions retain
`HasDerivAt` and the native `deriv`; no alternate derivative or absolute-continuity
predicate is introduced. The half-line theorem clamps time at the initial endpoint.

This foundation gives strong maximal-monotone evolution on arbitrary real Hilbert
spaces. From an initial point in the graph domain,
`IsMaximallyMonotone.mildEvolution_hilbert_strong_equation` proves the original
inclusion almost everywhere along the already constructed implicit-Euler semigroup.
Its time-Lipschitz bound comes from an initial graph value. The existing integral
solution inequality and maximality identify the derivative with a negative graph
value. Initial states merely in the closure of the domain retain the existing
continuous integral-solution statements.

The [projected-flow construction](PROJECTED_FLOWS.md) consequently gives its explicit
tangent-projection equation in arbitrary real Hilbert spaces as well. The new
Hilbert-space entry points preserve all earlier finite-dimensional theorem contracts.

The [regressions](../../OptimizationDynamicsTest/Core/HilbertRademacher.lean) work in `ℓ²(ℕ)`.
A corner curve has a constructed integral velocity across both sides, is
differentiable almost everywhere, and fails differentiability at the corner.
The actual projected trajectory of the identity field on the whole Hilbert space
is proved equal to `exp(-t) • p` using its native equation and Banach-space interval
uniqueness. The comparison trajectory is a conclusion of the test, not an existence input.

The [audit](../UPSTREAM_COMPATIBILITY.md) lists the reused weak-compactness, `L²`,
indicator and Bochner APIs. Toolchain and dependency pins are unchanged.
