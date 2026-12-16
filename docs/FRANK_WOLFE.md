# Actual canonical Frank–Wolfe paths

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

These results cover the canonical exact method on compact convex sets. Inexact
linear minimization, exact line search, short steps, and away steps require
further results. Entry 5.08 remains Partial, and entry 5.09 remains Unassessed.
