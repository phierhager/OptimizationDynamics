# Actual randomized block-gradient paths

```lean
import OptimizationDynamics.Convergence.BlockCoordinate.Randomized
```

The [dynamics](../../OptimizationDynamics/Dynamics/BlockGradient.lean) operate directly on
mathlib's finite `PiLp 2 E` product of real inner-product spaces. A sampled index `i`
updates only that coordinate:

```text
x⁺ = x - single i (Lᵢ⁻¹ • g(x)ᵢ).
```

`blockGradient L g x₀ ω n` constructs the actual trajectory recursively from the initial
point and sampled indices `ω : ℕ → ι`. The probability law is the existing
`Measure.infinitePi (fun _ ↦ p.toMeasure)` for any fixed `PMF ι`. No additional path
measure, coordinate embedding, adjoint projection, or orthogonal-block predicate is used.
Blocks may have different types and need not be finite-dimensional or complete.

## Smoothness and sampling constants

The objective's actual derivative is `innerSL ℝ (g x)`. Only the partial gradient of
block `i` must be `Lᵢ`-Lipschitz when that block varies. No globally Lipschitz full
gradient is required. The shared descent lemma, applied to the actual slice, proves
decrease of at least `‖g(x)ᵢ‖²/(2Lᵢ)` in every selected update. Positive `Lᵢ` also
gives pathwise objective monotonicity and initial sublevel containment.

Sampling enters through the explicit bound `Lᵢ ≤ C (p i).toReal` with `C > 0`.
Uniform sampling admits `C = card(ι) * maxᵢ Lᵢ`. Lipschitz-proportional sampling
`pᵢ = Lᵢ / ∑ⱼ Lⱼ` admits `C = ∑ⱼ Lⱼ`. More generally any positive fixed sampling
admits `C = maxᵢ Lᵢ/pᵢ`. The implementation accepts the ordinary PMF and this numerical
bound directly, avoiding a separate sampling-weight object.

## Derived expected rates

Finite-history integrability and exact fresh-draw averaging are proved in
[FinitePrefix](../../OptimizationDynamics/Foundations/Probability/FinitePrefix.lean).
They apply to arbitrary observables on the finite reachable set: no objective or
gradient measurability hypotheses, integrability witnesses, expected descent inequalities,
or supplied random trajectories are needed.

The [rate module](../../OptimizationDynamics/Convergence/BlockCoordinate/Randomized.lean)
derives expected decrease of `‖g(x)‖²/(2C)` and proves:

- For any objective floor, expected full-gradient squares are summable. Before each
  `T > 0`, some deterministic iteration has expected gradient square at most
  `2C (f(x₀)-fmin)/T`.
- For the existing PL inequality with `0 < μ ≤ C` and a global objective floor,
  expected gaps are nonnegative and at most `(1-μ/C)^n (f(x₀)-fmin)`.
- For a globally convex objective, a reference global minimum `xStar`, and an initial
  sublevel contained within radius `R > 0` of it, the expected gap is at most
  `2CR²/n` for `n > 0`. The reference minimum and radius are explicit inputs.

These use the shared scalar descent telescope, geometric recurrence, quadratic decrease,
and mathlib's integral Jensen inequality. They do not import the source project's parallel
PL or smoothness definitions.

## Regressions and remaining scope

The [regressions](../../OptimizationDynamicsTest/Convex/RandomizedBlockGradient.lean) use
`f(x) = ‖x‖²/2` on two real coordinates from `(1,1)`. Exact integration of the actual
two-step path accounts for both repeated and distinct selected blocks. Uniform sampling
has expected cost `1/4`; sampling with probabilities `(1/3,2/3)` has cost `5/18`, which
differs from the uniform answer. Actual derivatives and proved slice regularity also
exercise geometric rates at every horizon, expected residual summability, and the convex
bound with a proved initial sublevel radius.

## Actual accelerated sampled paths

```lean
import OptimizationDynamics.Convergence.BlockCoordinate.Accelerated
```

The [accelerated dynamics](../../OptimizationDynamics/Dynamics/AcceleratedBlockGradient.lean)
construct pairs `(y,z)` using the explicit parameter `θₙ = 2/(n+2M)` with `M = card(ι)`.
At `v = (1-θ)y + θz`, the next `y` is the existing selected block-gradient step; the next
`z` changes the same coordinate with step `1/(MθLᵢ)`. The rational schedule satisfies
`(1-θₙ₊₁)/θₙ₊₁² = 1/θₙ² - 1/4`. This one-sided recurrence replaces the source's
separate Tseng square-root sequence.

The [accelerated rate](../../OptimizationDynamics/Convergence/BlockCoordinate/Accelerated.lean)
derives the actual single-step averaged Lyapunov inequality from blockwise decrease,
the squared-distance expansion for the changed coordinate, and convex supporting
hyperplanes. Exact fresh-draw averaging and finite-history integrability transfer it to
the actual path under mathlib's uniform infinite product law. A reference global minimum
makes the objective gaps nonnegative, so the one-sided scalar recurrence telescopes.

Starting both state coordinates at `x₀`, the expected objective gap of the first
coordinate at iteration `n+1` is nonnegative and at most

```text
4M²/(n+2M)² * ((1-M⁻¹)(f(x₀)-f(xStar)) + 1/2 ∑ᵢ Lᵢ ‖(x₀-xStar)ᵢ‖²).
```

There is no initial sublevel radius assumption, finite-dimensionality assumption, or
ambient completeness assumption. Paths, finite-history integrability, and Lyapunov
estimates are derived. The theorem explicitly applies after at least one actual update.

The [accelerated regressions](../../OptimizationDynamicsTest/Convex/AcceleratedBlockGradient.lean)
use the same two-coordinate quadratic. Draws `(0,1,0)` give `y₂=0` and
`z₂=(0,-1/4)`, then `y₃=(0,-1/12)`, exercising the actual momentum state. Exact integration
of all eight length-three histories gives expected objective `145/1152`. Actual derivatives,
block regularity and convexity also exercise the full bound at every horizon.

## Derived regularity and fresh epochs

[BlockSmoothGradient](../../OptimizationDynamics/Operator/BlockSmoothGradient.lean)
contains the reusable slice quadratic model used by the actual coordinate-step
descent theorem. For convex objectives, finite Jensen combines those slice models
into a full quadratic upper model with constant `M B` whenever `Lᵢ ≤ B`. The existing
smooth convex interpolation theorem then derives full-gradient `M B`-Lipschitzness
for `B > 0`. No full-gradient regularity, finite dimension, completeness, or separate
block decomposition is supplied. On complete blocks, combining this with the
[PL minimum construction](PL_QUADRATIC_GROWTH.md) supplies actual closest minima
and distance bounds from the original block hypotheses.

The existing [finite-prefix integration module](../../OptimizationDynamics/Foundations/Probability/FinitePrefix.lean)
now proves exact averaging of a whole fresh epoch starting at sample `k₀`, after
freezing all preceding samples. It supports nonidentical independent finite marginals,
arbitrary finite-history observables, and empty epochs. The IID specialization is a
nested expectation under two copies of the existing infinite product law. Both use
ordinary function composition and shifted indices; no extra path law or epoch object
is introduced.

[Regressions](../../OptimizationDynamicsTest/Convex/CoordinateEpochFoundations.lean) show the
full constant `2` is necessary for a coupled quadratic whose block constants are `1`.
A nonconvex cross term has zero same-coordinate regularity and a nonconstant gradient,
checking the role of convexity. Two fresh uniform draws both match a preceding draw
with probability `1/4`; reusing that draw would give `1`. A nonidentical deterministic
example also checks the epoch offset and its own marginals.

## Actual monotone accelerated restarts

```lean
import OptimizationDynamics.Convergence.BlockCoordinate.Restarted
```

The [restart dynamics](../../OptimizationDynamics/Dynamics/RestartedAcceleratedBlockGradient.lean)
construct the accepted outer path from any deterministic epoch schedule `K : ℕ → ℕ`.
Epoch `r` starts both accelerated states at the preceding accepted point, uses `K r`
new draws starting at `∑ t < r, K t`, and accepts the candidate if its objective is
at most the preceding value. Every accepted objective is nonincreasing. Empty epochs
consume no draws and preserve the point. There is no extra acceptance or sample-law object.

The [rate proofs](../../OptimizationDynamics/Convergence/BlockCoordinate/Restarted.lean)
assume actual derivatives, positive block constants bounded by `B > 0`, block regularity,
convexity, the shared PL inequality with `μ > 0`, and a global objective floor `fmin`.
Blocks are complete real inner-product spaces and may be infinite-dimensional. Full-gradient
regularity and a closest global minimum are constructed from those inputs. The proof
supplies finite-history integrability and exact fresh-epoch averaging; no minimizing point,
quadratic growth, epoch energy estimate, or epoch contraction is assumed.

Let `M = card(ι)` and `A = 1-M⁻¹+B/μ`. Each completed epoch has the derived factor

```text
qᵣ = 1                                      if Kᵣ = 0,
qᵣ = min(1, 4M² A / (Kᵣ-1+2M)²)             if Kᵣ > 0.
```

At every completed epoch `R`, the expected objective gap is nonnegative and at most
`(∏ r < R, qᵣ) (f(x₀)-fmin)`. Thus short epochs retain the monotone bound instead of
being assigned an unsupported strict contraction. A positive fixed period whose numeric
factor is at most `ζ ∈ (0,1)` gives `ζ^R (f(x₀)-fmin)`. The explicit constructed period

```text
K = ceil(sqrt(8M² A)) + 1
```

guarantees expected halving at each epoch, after `R K` total coordinate evaluations.
This theorem supplies its period and verifies the numerical threshold itself.

[Restart regressions](../../OptimizationDynamicsTest/Convex/RestartedBlockGradient.lean) check
distinct selected coordinates across an empty intervening epoch, rejection of an actual
objective-increasing candidate, and exact uniform two-epoch expected objective `1/4`.
Actual derivative and block regularity also give the all-horizon geometric bound for
period `5` on the two-coordinate quadratic. A mixed schedule of lengths `(0,5,1,5)`
has the derived expected bound `9/64`, exercising both empty and too-short epoch factors.

## Universal periods without a PL input

```lean
import OptimizationDynamics.Convergence.BlockCoordinate.UniversalRestart
```

The [constructed schedule](../../OptimizationDynamics/Dynamics/CoordinateRestartSchedule.lean)
`coordinateRestartPeriod K₀ r = 2^(padicValNat 2 (r+1)) K₀` has initial lengths
`K₀, 2K₀, K₀, 4K₀, K₀, 2K₀, K₀, 8K₀, …`. Its algorithmic inputs contain no PL
modulus, curvature estimate, successful epoch length, or supplied multiplicity facts.
Existing natural-valuation and multiples-counting lemmas prove the bucket counts
and the exact cumulative work after `2^p` epochs:

```text
T = (p+2) 2^p K₀ / 2.
```

The [rate module](../../OptimizationDynamics/Convergence/BlockCoordinate/UniversalRestart.lean)
first proves expected halving for each epoch above the constructed threshold, on
any deterministic schedule. If `i ≤ p` and `2^i K₀` reaches that threshold, the actual
universal trajectory therefore has expected gap at most

```text
(1/2)^(2^(p-i)) (f(x₀)-fmin).
```

The count of long epochs is proved for the actual schedule. The theorem also returns
its exact work formula. For every positive `K₀`, a further theorem constructs a sufficient
phase `i` and proves the bound for all `p ≥ i`; no phase or successful period is supplied.
These are expected objective bounds at completed power-of-two epoch prefixes, with
the same complete real inner-product blocks and actual convex PL assumptions as above.

[Regressions](../../OptimizationDynamicsTest/Convex/UniversalRestart.lean) check the first eight
periods, total work `20` for `K₀=1` and eight epochs, and the phase constraint in the
long-epoch count. Two actual epochs have lengths one and two, use three independent
draws, and have exact expected objective `1/8` on the two-coordinate quadratic.
The eventual-rate factory is exercised without a phase or tuned period as input.

Adaptive sampling and history-dependent restart rules, composite coordinate proximal updates,
and sharper weighted-radius constants remain outstanding in the research ledger.
See the [source and compatibility audit](../UPSTREAM_COMPATIBILITY.md).
