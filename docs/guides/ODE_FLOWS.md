# Constructed global ODE evolution and flows

```lean
import OptimizationDynamics.Foundations.Analysis.ODE.Flow
```

Let `E` be a real Banach space and `f : ℝ → E → E`. The inputs are a uniform
spatial bound `∀ t, LipschitzWith K (f t)`, with `K : NNReal`, and time
continuity `∀ x, Continuous (fun t ↦ f t x)`. The ambient space may be infinite
dimensional. The vector-field values may be unbounded in both time and state.

The [existence construction](../../OptimizationDynamics/Foundations/Analysis/ODE/GlobalLipschitz.lean)
extends local Picard–Lindelöf solutions with a uniform positive time step. A
[shared gluing theorem](../../OptimizationDynamics/Foundations/Analysis/ODE/Piecewise.lean)
joins standard `IsIntegralCurveOn` solutions on adjacent closed intervals.
Uniqueness on overlaps constructs one curve on the whole real line.

`ODE.exists_unique_integralCurve_of_lipschitzWith` constructs a unique global
`IsIntegralCurve` through every time and initial point. The actual trajectory is
`ODE.globalLipschitzEvolution hLip hcont s x`, evaluated at final time `t`.
It starts at `x` at time `s` and satisfies the original differential equation
everywhere. Its definition selects from proved existence.

The actual evolution has an exact restart law at every intermediate time and a
reverse evolution recovering the initial state. The
[continuity results](../../OptimizationDynamics/Foundations/Analysis/ODE/Evolution.lean)
give the spatial estimate

`dist (Φ(s,t,x)) (Φ(s,t,y)) ≤ dist x y * exp(K * |t-s|)`.

Evolution is jointly continuous in both times and the initial state. Evolution
between any two fixed times is a standard homeomorphism, with reverse evolution
as its inverse. These facts follow from the constructed curves and Grönwall
estimates.

The [bundled constructions](../../OptimizationDynamics/Foundations/Analysis/ODE/Flow.lean)
reuse mathlib's existing types:

- `globalLipschitzFlow` constructs `Flow ℝ E` for an autonomous globally Lipschitz
  field. Its actual orbits are integral curves. Constant fields give translations,
  and scalar linear fields give exponential scaling at every real time.
- `globalLipschitzSemiflow` restricts time to `NNReal`.
  `globalLipschitzSemiflowOn` restricts further to any forward-invariant subset,
  retaining its ordinary subtype topology. The subset need not be backward invariant.
- `globalLipschitzSkewFlow` constructs `Flow ℝ (ℝ × E)` for the nonautonomous field.
  It advances the clock and evolves the state using the constructed cocycle.
  Every actual orbit solves the time-augmented field `(1, f time state)`.

The [regressions](../../OptimizationDynamicsTest/Dynamics/GlobalODE.lean) identify actual
solutions for unbounded time forcing and an unbounded linear field. They also
instantiate existence for square-root time forcing, check joint continuity and
the skew-product update, and distinguish the two-parameter evolution from an
autonomous state-only group law. Translation restricted to `[0,∞)` gives an actual
semiflow whose time-one map is proved not surjective.

This develops the uniformly globally Lipschitz spatial case. The separate
[Carathéodory construction](CARATHEODORY.md) allows measurable time dependence
and integrable spatial bounds on finite intervals. General local and maximal
flows, continuation on open domains, and set-valued differential inclusions
remain further parts of the P0 program.
