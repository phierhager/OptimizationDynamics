# Constructed proximal alternating minimization

```lean
import OptimizationDynamics.Convergence.ProximalAlternating.Basic
import OptimizationDynamics.Convergence.ProximalAlternating.KL
```

The [update](../../OptimizationDynamics/Dynamics/Splitting/ProximalAlternating.lean) performs
two actual proximal minimizations of the full extended-real objective `φ`:

```text
x⁺ ∈ argmin_u φ(u,y)  + ‖u-x‖²/(2α),
y⁺ ∈ argmin_v φ(x⁺,v) + ‖v-y‖²/(2β).
```

Both minimizer sets are the existing `Prox.proximalPoints`, with finite effective domains
and guarded real values. The second slice uses `x⁺`. The interface does not assume a
minimizer selector, unique block minima, convexity, or a closed effective domain.

## Actual minima, paths, and descent

On proper normed groups, a jointly lower-semicontinuous objective with no negative
infinity, a real lower bound, and a finite initial pair constructs both block minimizers
for every `α, β > 0`. Iteration on the finite effective domain constructs an infinite
path. This uses compact balls for existence; it does not assert proximal existence in
arbitrary infinite-dimensional Hilbert spaces.

Each actual update satisfies extended-real sufficient decrease. For the **ordinary
product max norm**, the uniform coefficient is

```text
a = min(α⁻¹, β⁻¹)/2 > 0,
φ(x⁺,y⁺) + a*‖(x⁺,y⁺)-(x,y)‖² ≤ φ(x,y).
```

The two coordinate quadratic penalties bound this max-norm penalty. The underlying
proximal energy comparison is valid on normed groups and retains infinite initial values.

## Composite subgradients

For critical convergence, let

```text
φ(x,y) = g(x) + f(y) + Q(x,y).
```

The nonsmooth terms are extended-real, lower semicontinuous, and never negative infinity.
The real coupling `Q` has an actual total derivative with partial continuous linear
functionals `X` and `Y`. A uniform cross bound is required only for the first partial:

```text
‖X(x,v)-X(x,y)‖ ≤ L*‖v-y‖,       L ≥ 0.
```

Proximal optimality and smooth subtraction give actual regular subgradients of `g` and
`f`. The shared regular product rule and smooth addition then construct a composite
regular, hence norm-limiting, subgradient at the new pair. Its components are

```text
ξ₁ = innerSL(α⁻¹ • (x-x⁺)) + X(x⁺,y⁺) - X(x⁺,y),
ξ₂ = innerSL(β⁻¹ • (y-y⁺)).
```

The full continuous-dual functional is `ξ₁ ∘ fst + ξ₂ ∘ snd`. Its norm is at most
`b*‖(x⁺,y⁺)-(x,y)‖`, where `b = α⁻¹ + β⁻¹ + L > 0`. This is the standard
new-iterate/preceding-step relative-error bound. No composite subgradient is supplied.

## Constructed critical convergence

The [convergence theorem](../../OptimizationDynamics/Convergence/ProximalAlternating/KL.lean)
constructs a finite-length path and its critical limit when both blocks are proper real
inner product spaces, the full objective has a real lower bound, the finite initial
sublevel is compact, and the objective has the local intrinsic KL property at critical
points. The parameters `α, β` are positive constants. No path, energy limit, common
cluster level, or subsequence energy-continuity hypothesis is assumed.

Descent confines the path to its compact initial sublevel and makes the steps vanish.
Both new and preceding pairs of a cluster subsequence approach the same point. Comparing
the two actual block minima with that finite cluster pair gives an upper energy bound;
all coupling differences and quadratic errors vanish. Lower semicontinuity gives the
reverse limiting inequality. Thus the required matching cluster energies are proved
even for discontinuous nonsmooth terms. The existing compact-descent KL theorem then
constructs the common finite cluster level and the critical limit. Shifting by one
iterate uses constructed new-iterate subgradients without an initial subgradient assumption.

## Verification and sources

The [regressions](../../OptimizationDynamicsTest/Convex/ProximalAlternating.lean) use the coupled
quadratic `x²-xy+y²`. Its constructed path from `(3,0)` has first pair `(1,1/3)`, so both
blocks change and the second uses the new first coordinate. Actual partial derivatives,+a nonvacuous power KL inequality, and a compact sublevel construct convergence to zero.
Another example uses two infinite-off-domain penalties on `{0,1}` and a quadratic
coupling; its effective domain is proved nonconvex and the theorem constructs its path
and critical limit with lower semicontinuity alone.

The results adapt the proximal alternating framework of Attouch, Bolte, Redont, and
Soubeyran (2010), DOI [10.1287/moor.1100.0449](https://doi.org/10.1287/moor.1100.0449).
They reuse the existing proximal, regular/limiting subgradient, product, and compact KL
interfaces on the unchanged toolchain. See the [compatibility audit](../UPSTREAM_COMPATIBILITY.md).


[Ordinary exact coordinate minimization](BLOCK_COORDINATE.md) constructs unregularized
slice minima from compact initial sublevels. Its cluster and convergence statements use
separate uniqueness hypotheses; its oscillating tie example explains why monotone energy
alone does not give convergence.
