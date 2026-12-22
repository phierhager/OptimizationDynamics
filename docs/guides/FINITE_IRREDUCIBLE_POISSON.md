# Original finite irreducibility, Poisson solutions and sampled averages

[FinitePoissonPower](../../OptimizationDynamics/Probability/FinitePoissonPower.lean)
constructs an original one-step Poisson solution when an original transition
power `K^m` has a positive common component of mass `δ`. It reuses the existing
absolutely summable Green-series solver for `K^m`. If that solver gives `u`, the
new bias is the finite sum

```text
b = u + Ku + … + K^(m−1)u.
```

Native matrix/vector associativity identifies the original observable iterate
with the matrix-power operator. Native finite telescoping proves
`b − Kb = f − π(f)`. Original invariant expectations center every summand.
Original probability rows do not enlarge the supremum norm, giving
`‖b‖ ≤ m · 2‖f‖/δ`. The original centered solution is unique. Native primitivity
constructs the power, component, unique original invariant law and these
solutions for every observable. A separate original Green-series summability
argument is unnecessary for this construction.

[FiniteLazy](../../OptimizationDynamics/Probability/FiniteLazy.lean) forms the native
matrix `L = (I + K)/2`. It proves stochasticity, exact distribution and observable
updates, and the equivalence of original and holding-chain invariant laws.
Every original positive graph edge remains positive. Mathlib's existing quiver
prefunctor maps original paths without changing their lengths, so original
native irreducibility is preserved. The added positive holding entries then
construct native primitivity. No new graph or path representation is added.

[FiniteIrreduciblePoisson](../../OptimizationDynamics/Probability/FiniteIrreduciblePoisson.lean)
therefore covers **every original finite irreducible chain, including periodic
chains**. It constructs the unique original invariant probability and a positive
constant `C` such that each observable has a unique centered original Poisson
solution with `‖b‖ ≤ C‖f‖`. The holding-chain solution is divided by two; the exact
identity `(I−K)(u/2) = (I−L)u` recovers the original equation. Doubling original
solutions and using powered-chain uniqueness proves original uniqueness.

[The sampled ergodic theorems](../../OptimizationDynamics/Convergence/MarkovChain/Irreducible.lean)
use these constructed biases with the existing actual-path Poisson martingale
strong law. Both original native primitivity and original native irreducibility
give the unique invariant law and almost-sure empirical-average convergence
from every native initial probability, for every real observable. The path law
is the actual original kernel trajectory measure; the holding chain is used
only inside the irreducible Poisson construction. No trajectory, bias,
minorization or average-convergence certificate is supplied by the caller.

[Regressions](../../OptimizationDynamicsTest/Core/IrreduciblePoisson.lean) use a deterministic
three-cycle. Native irreducibility follows from its computed original powers.
The constructed invariant equations identify the uniform law, and the original
Poisson equations compute the centered bias `(-2/3, 1/3, 1/3)` for the observable
`(0,1,2)`. Its original centered Green series is proved **not summable**: the
terms at times `3n` remain `−1`. Thus the periodic construction cannot use that
original series as a solver. Nevertheless actual original sampled averages
converge almost surely to `1` from every initial probability. The random holding
chain separately has the same sampled mean through the native primitive theorem.

The matrix-to-kernel bridge forwards the existing finite Markov-kernel instance
for native `Matrix` inputs, avoiding reliance on unfolding the matrix type
during typeclass search. Existing theorem contracts remain unchanged.
General-state Poisson existence, Harris recurrence and unbounded-observable
ergodic extensions remain further scope. The toolchain and dependencies are unchanged.
