# Constructed Frank–Wolfe variants

```lean
import OptimizationDynamics.Convergence.FrankWolfe.Basic
```

The [dynamics](../OptimizationDynamics/Dynamics/FrankWolfe.lean) construct a linear
minimum on a nonempty compact set `C` using the ordinary `IsMinOn` interface.
`frankWolfeAtom hC hne (D x)` is the chosen point minimizing the continuous linear
functional `D x`. The step moves toward this point, and `frankWolfe` recursively
takes the canonical steps `2/(n+2)`. Convexity of `C` proves feasibility of every
actual iterate. The input contains neither an oracle nor a trajectory witness.

The [rate proofs](../OptimizationDynamics/Convergence/FrankWolfe/Basic.lean) assume
`ConvexOn ℝ C f`, actual Fréchet derivatives `D x` at every `x ∈ C`, and
`LipschitzOnWith L D C`, where `L : NNReal` may be zero. The ambient real normed
space may be incomplete and infinite dimensional. Let `A = L * Metric.diam C ^ 2`.

- `frankWolfe_objective_le` proves `f(xₙ) - f(z) ≤ 2 A/(n+2)` for every
  feasible comparator `z` and every `n ≥ 1`.
- `frankWolfe_exists_gap_le` constructs an index `k ∈ [K,2K]`, for every
  `K ≥ 1`, with `GapLE D C xₖ (9 A/(2(K+1)))`. This is the existing VI gap
  certificate: `D xₖ (xₖ-y)` is at most the displayed number for every `y ∈ C`.
  Compactness and derivative continuity construct the objective minimum used in
  the proof; the theorem requires no supplied minimizer.
- `frankWolfe_exists_minimum_tendsto` constructs `z ∈ C` minimizing `f` and proves
  that the actual objective values tend to `f z`.

The shared descent lemma derives the segment model from the derivative and
Lipschitz hypotheses. The gap at a constructed linear minimum bounds every
linearized comparator; finite sums telescope over the actual path. There is no
additional curvature predicate, scalar-supremum gap object, or trajectory predicate.

The [regressions](../OptimizationDynamicsTest/FrankWolfe.lean) check the exact
trajectory `1,-1,1/3,-1/3,1/5` for `f(x)=x²/2` on `[-1,1]`, instantiate both
rate factories from calculus hypotheses, and show that an affine objective with
`L=0` invalidates extending the primal bound to `n=0`. A separate actual first
step increases the quadratic objective from `1/8` to `1/2`, so objective
monotonicity is not assumed for the canonical open-loop steps.

## Exact line search and short steps

```lean
import OptimizationDynamics.Convergence.FrankWolfe.LineSearch
import OptimizationDynamics.Convergence.FrankWolfe.ShortStep
```

[Exact line search](../OptimizationDynamics/Dynamics/FrankWolfe/LineSearch.lean)
constructs a minimizing parameter on the whole segment `[0,1]` toward the
constructed linear minimum. Continuity of `f` on `C` suffices for this construction;
the objective need not be convex or differentiable. The feasible update is an
ordinary map `C → C`, and `frankWolfeLineSearch` uses `Function.iterate` with an
`IsIteration` bridge. Supply the starting point as `x₀ : C`.

[Short steps](../OptimizationDynamics/Dynamics/FrankWolfe/ShortStep.lean) use
`min 1 (D x (x-s)/(L * ‖x-s‖²))` with the actual chosen linear minimum `s`.
The feasible map `frankWolfeShortStep` and actual path
`frankWolfeShortStepIterate` again use ordinary function iteration on `C`.
At `L=0` the quotient formula gives step zero and the actual path is stationary.

The [shared local model](../OptimizationDynamics/Dynamics/FrankWolfe/Smooth.lean)
keeps the actual direction-norm coefficient `L * ‖x-s‖²`; its diameter bound is
derived. The [short-step proof](../OptimizationDynamics/Dynamics/FrankWolfe/ShortStepSmooth.lean)
derives comparison with every feasible quadratic-model parameter for `L>0`.
Sufficient decrease and monotonicity also cover `L=0`.

The [scalar engine](../OptimizationDynamics/Sequences/ConditionalGradient.lean)
proves the canonical quadratic recurrence bound and the dyadic-window gap telescope
once. All three methods derive the scalar hypotheses from their actual updates.
The canonical module uses the same engine with its original theorem statements.

For convex `f` with the same derivative and Lipschitz hypotheses as above, both
minimizing variants satisfy the same objective and VI gap envelopes. Exact line
search permits `L=0`; the short-step rate theorems require `L>0`. Their minimum
and objective-limit factories construct the needed global minimum from compactness.
All results retain arbitrary real normed spaces without completeness or finite
dimension. For nonconvex objectives, exact line search under continuity and short
steps under domain smoothness have monotone objective values converging to a real level.

The regressions distinguish the variants from canonical steps: from `1`, both
minimizing updates reach `0` on the first quadratic step. They instantiate the
objective, gap and limit factories at symbolic horizons. An affine objective with
`L=0` gives an actual short-step path fixed at `1` with a positive VI gap at every
horizon, verifying the positive-smoothness restriction in its rate theorems.

Inexact linear minimization, affine-invariant curvature refinements and further
variants remain in entry 5.08, which stays Partial. Away steps are the separate
Unassessed entry 5.09.
