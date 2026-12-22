# Constructed Frank–Wolfe variants

```lean
import OptimizationDynamics.Convergence.FrankWolfe.Basic
```

The [dynamics](../../OptimizationDynamics/Dynamics/FrankWolfe.lean) construct a linear
minimum on a nonempty compact set `C` using the ordinary `IsMinOn` interface.
`frankWolfeAtom hC hne (D x)` is the chosen point minimizing the continuous linear
functional `D x`. The step moves toward this point, and `frankWolfe` recursively
takes the canonical steps `2/(n+2)`. Convexity of `C` proves feasibility of every
actual iterate. The input contains neither an oracle nor a trajectory witness.

The [rate proofs](../../OptimizationDynamics/Convergence/FrankWolfe/Basic.lean) assume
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

The [regressions](../../OptimizationDynamicsTest/Core/FrankWolfe.lean) check the exact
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

[Exact line search](../../OptimizationDynamics/Dynamics/FrankWolfe/LineSearch.lean)
constructs a minimizing parameter on the whole segment `[0,1]` toward the
constructed linear minimum. Continuity of `f` on `C` suffices for this construction;
the objective need not be convex or differentiable. The feasible update is an
ordinary map `C → C`, and `frankWolfeLineSearch` uses `Function.iterate` with an
`IsIteration` bridge. Supply the starting point as `x₀ : C`.

[Short steps](../../OptimizationDynamics/Dynamics/FrankWolfe/ShortStep.lean) use
`min 1 (D x (x-s)/(L * ‖x-s‖²))` with the actual chosen linear minimum `s`.
The feasible map `frankWolfeShortStep` and actual path
`frankWolfeShortStepIterate` again use ordinary function iteration on `C`.
At `L=0` the quotient formula gives step zero and the actual path is stationary.

The [shared local model](../../OptimizationDynamics/Dynamics/FrankWolfe/Smooth.lean)
keeps the actual direction-norm coefficient `L * ‖x-s‖²`; its diameter bound is
derived. The [short-step proof](../../OptimizationDynamics/Dynamics/FrankWolfe/ShortStepSmooth.lean)
derives comparison with every feasible quadratic-model parameter for `L>0`.
Sufficient decrease and monotonicity also cover `L=0`.

The [scalar engine](../../OptimizationDynamics/Sequences/ConditionalGradient.lean)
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

## Inexact linear minimization

```lean
import OptimizationDynamics.Convergence.FrankWolfe.Inexact
```

The [inexact dynamics](../../OptimizationDynamics/Dynamics/FrankWolfe/Inexact.lean)
accept a feasible oracle map `a : ℕ → C → C`. The actual path
`frankWolfeInexact` uses canonical step sizes and the shared
[`scheduledIteration`](../../OptimizationDynamics/Dynamics/FixedPoint/ScheduledIteration.lean)
constructor. This constructor has existence, uniqueness and restart laws on
arbitrary state spaces. Feasibility follows from the state type and convexity.

The oracle quality uses the existing
[`IsApproxMinOn`](../../OptimizationDynamics/Oracle/ApproxMin.lean) predicate,
now shared with the game stability modules. For `δ : NNReal`, the tolerance at
time `n` is `δ * A/2 * (2/(n+2))`, with `A = L * Metric.diam C ^ 2`.
The [local proof](../../OptimizationDynamics/Dynamics/FrankWolfe/InexactSmooth.lean)
derives a true-gap descent estimate with effective constant `A * (1+δ)`.
The approximate oracle gap need not be nonnegative.

The [convergence results](../../OptimizationDynamics/Convergence/FrankWolfe/Inexact.lean)
give objective error `2 A (1+δ)/(n+2)` for `n≥1`, a true `GapLE` bound
`9 A (1+δ)/(2(K+1))` at an actual iterate in `[K,2K]`, and objective-value
convergence to a constructed minimum. They allow `L=0` and `δ=0` in arbitrary
real normed spaces. Compactness also constructs a feasible oracle family for
every nonnegative tolerance schedule; `frankWolfeInexactOracle_rates` derives
all three guarantees from the original compact convex calculus data.

The regression oracle returns `0` at time zero and exact linear minima later
for the scalar quadratic above. Its first answer is proved not to be an exact
minimum, and its actual first iterate is `0`. Symbolic-horizon objective and
true-gap bounds and the minimum-limit factories are kernel checked.
An affine objective with `L=0` also instantiates the constructed-oracle rate at
every `n≥1`, so this boundary is tested separately from the stationary short steps.

Affine-invariant curvature refinements and further
variants remain in entry 5.08, which stays Partial. Away steps are the separate
Unassessed entry 5.09.
