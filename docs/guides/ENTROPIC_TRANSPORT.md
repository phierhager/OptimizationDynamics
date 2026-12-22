# Finite entropic transport and regularization bias

[Entropic](../../OptimizationDynamics/Game/Transport/Entropic.lean) reuses the
original finite `Transport.IsCoupling` and `transportCost`, the compact coupling
polytope, and `Geometry.Simplex.Entropy`'s negative entropy and Gibbs inequality.
It defines the actual objective

`entropicTransportCost C ε π = transportCost C π + ε * couplingEntropy π`,

where `couplingEntropy π = negEntropy (Function.uncurry π)` and `0 log 0 = 0`.
There is no new coupling predicate or replacement entropy theory.

## Constructed unique minima

For every finite real cost matrix and `ε > 0`, nonnegative marginals of equal
total mass have a unique entropic minimizer. Strict convexity is proved on the
closed coupling polytope, including its boundary. Continuity and compactness
construct the minimum. The existence theorem takes the marginals, cost and
positive regularization, with no supplied minimizing plan, scaling factors,
contraction or iteration certificate.

`entropicCoupling` chooses from this proved existence and has public feasibility
and minimality theorems. Arbitrary finite total masses, zero total mass, zero
rows/columns, rectangular arrays and empty index types are included. A separate
feasibility-input version reuses any existing coupling construction.

## Bias and the zero-regularization limit

For probability mass, the existing Gibbs variational inequality gives

`-log(card (α × β)) ≤ couplingEntropy π ≤ 0`.

Comparing the actual entropic and unregularized minimizers proves

`0 ≤ transportCost C (entropicCoupling ...) - optimalTransportCost p q C`

and bounds this difference by `ε * log(card (α × β))`. This estimate applies to
any real cost matrix and permits zero marginal entries. Any positive sequence
`εₙ → 0` therefore gives convergence of these actual plans' linear costs to the
attained unregularized value. It is a limit of exact regularized optimizers;
that parameter limit is separate from the actual positive finite Sinkhorn
iteration convergence proved in [the scaling extension](SINKHORN.md).

## Log potentials and exact gaps

For two couplings `π,ρ` of the same marginals, potentials satisfying

`C(a,b) + ε * log(π(a,b)) = u(a) + v(b)`

give the exact objective-gap identity

`entropicTransportCost C ε ρ - entropicTransportCost C ε π = ε * relativeEntropy ρ π`.

This algebraic identity uses the marginal equations and the existing finite real
entropy formula. Its interpretation as KL requires a strictly positive reference
plan `π`. With that positivity and `ε ≥ 0`, the existing Gibbs inequality proves
minimality. If `ε > 0`, strict
convexity identifies `π` with the constructed optimizer. These are sufficient
optimality certificates. [The scaling extension](SINKHORN.md) now constructs positive factors and proves
log-potential existence for the actual minimizer when both marginals are strictly
positive. Further support-dependent necessity remains.

## Independent checks and provenance

[EntropicTransport](../../OptimizationDynamicsTest/Game/EntropicTransport.lean) identifies
an actual constructed optimum with entries `1/3` on the diagonal and `1/6` off it
for a negative-cost problem. An independently specified diagonal plan has lower
linear cost, so the regularized optimizer is genuinely different from a primal
linear optimizer. The exact relative-entropy gap is checked separately.

Two distinct feasible couplings minimize the zero-regularization zero-cost
problem, showing why strict positivity of `ε` matters. Other regressions check
zero columns of the actual optimizer, rectangular nonuniform marginals, the
explicit schedule `εₙ = 1/(n+1)`, and empty and zero-mass problems.

The seven headlines are standard finite entropy and transport facts, tagged
`@[folklore]`, with reviewed names and pinned statements. The actual optimizer's
feasibility/minimality and the entropy bounds and identification contract are
also pinned. No additional reference locator or mathematical authorship is claimed.

General measure entropic transport, extended relative-entropy objectives,
further support-dependent positivity and log-potential necessity, general measure
Sinkhorn convergence, Schrödinger bridges, and strong transport duality remain
in the [P2 dependency plan](P2_FORMALIZATION.md). Roadmap entry 23.06 is Partial.

[Actual finite positive Sinkhorn iterates](SINKHORN.md) now have derived geometric
convergence to this same original optimizer. Their hypotheses exclude zero
marginals; the broader minimizer theorem above retains its stated scope.
