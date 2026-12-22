# Forward invariance and input-to-state bounds

```lean
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Invariance
```

The [global Carathéodory construction](CARATHEODORY.md) supplies actual trajectories
from the original locally integrable field data on arbitrary real Banach spaces.
The invariance and stability results below use those constructed trajectories.
They do not take a trajectory or a trapping certificate as an existence hypothesis.

For a real absolutely continuous function, an almost everywhere nonpositive
derivative strictly above a barrier prevents crossing that barrier from below.
A last-exit argument and mathlib's scalar fundamental theorem of calculus prove
this criterion. No integral-velocity representation or everywhere differentiability
is assumed. The condition is imposed immediately above the stated barrier.

For a Hilbert-space curve, applying this scalar criterion to squared norm gives
closed-ball preservation from an a.e. derivative with nonpositive radial component
on the strict exterior. The generic curve theorem needs no completeness.

For original locally integrable field data `hf`, the theorem
`hf.evolution_mapsTo_closedBall hst c R hinner` instead gives forward invariance
for the actual evolution map. Its original field condition is

`∀ᵐ r ∂volume.restrict (Ici s), ∀ x, R < ‖x-c‖ → inner ℝ (x-c) (f r x) ≤ 0`.

Every initial point in `closedBall c R` stays there at every later time. The ball
need not be compact, the Hilbert space may be infinite dimensional, and the center
is arbitrary. Time dependence may be discontinuous. General closed constraint
sets and a boundary-only Nagumo criterion remain further work.

An original quadratic radial estimate

`inner ℝ (y-c) (f r y) ≤ -μ * ‖y-c‖² + C`

almost everywhere in forward time, with `μ>0`, gives the actual squared-distance
bound at every `t≥s`:

`‖hf.evolution s x t-c‖² ≤ ‖x-c‖² exp(-2μ(t-s)) + (C/μ)(1-exp(-2μ(t-s)))`.

The derivative of squared distance is derived from the constructed path's a.e.
equation. A specialization of the existing signed L¹ comparison theorem supplies
the affine exponential estimate.

For additive inputs, `hf.add_linear_input B hu` derives the original driven-field
conditions for `f r x + B (u r)` from the original drift data, a bounded linear map
`B : U →L[ℝ] H`, and a locally integrable input `hu`. The driven trajectory is then
constructed by the same global existence theorem.

If the drift satisfies `inner ℝ (y-c) (f r y) ≤ -μ * ‖y-c‖²` a.e., `μ>0`, and
`‖u r‖ ≤ M` a.e. in forward time with `M≥0`, the actual trajectory obeys

`‖(hf.add_linear_input B hu).evolution s x t-c‖ ≤ ‖x-c‖ exp(-(μ/2)(t-s)) + ‖B‖ M/μ`.

It eventually enters every strict enlargement of the input-gain ball. The input
and state spaces need not be finite dimensional or separable. The decay coefficient
in this norm bound is conservative; the explicit asymptotic gain is attained in
the scalar constant-input regression. Nonadditive inputs and general nonlinear
input-to-state Lyapunov criteria are outside this result.

The [regressions](../../OptimizationDynamicsTest/Dynamics/CaratheodoryInvariance.lean) identify
the actual trajectory `1+(x-1)exp(-(t-s))`, instantiate the input estimate, and prove
that the response from zero tends to the gain one. They also check an arbitrary
nonzero ball center, backward-invariance failure despite invertible evolution,
actual barrier crossing when the derivative is checked only beyond a more distant
barrier, and an unbounded actual response to the same bounded input with zero damping.

The [audit](../UPSTREAM_COMPATIBILITY.md) records the selected source and native APIs.
Separate [differential-inclusion results](DIFFERENTIAL_INCLUSIONS.md) construct
bounded and linearly growing autonomous inclusion trajectories from original data.
