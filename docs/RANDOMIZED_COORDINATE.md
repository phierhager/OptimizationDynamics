# Actual randomized block-gradient paths

```lean
import OptimizationDynamics.Convergence.BlockCoordinate.Randomized
```

The [dynamics](../OptimizationDynamics/Dynamics/BlockGradient.lean) operate directly on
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
[FinitePrefix](../OptimizationDynamics/ForMathlib/Probability/FinitePrefix.lean).
They apply to arbitrary observables on the finite reachable set: no objective or
gradient measurability hypotheses, integrability witnesses, expected descent inequalities,
or supplied random trajectories are needed.

The [rate module](../OptimizationDynamics/Convergence/BlockCoordinate/Randomized.lean)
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

The [regressions](../OptimizationDynamicsTest/RandomizedBlockGradient.lean) use
`f(x) = ‖x‖²/2` on two real coordinates from `(1,1)`. Exact integration of the actual
two-step path accounts for both repeated and distinct selected blocks. Uniform sampling
has expected cost `1/4`; sampling with probabilities `(1/3,2/3)` has cost `5/18`, which
differs from the uniform answer. Actual derivatives and proved slice regularity also
exercise geometric rates at every horizon, expected residual summability, and the convex
bound with a proved initial sublevel radius.

Adaptive sampling, acceleration and restart, composite coordinate proximal updates,
and sharper weighted-radius constants remain outstanding in the research ledger.
See the [source and compatibility audit](UPSTREAM_COMPATIBILITY.md).
