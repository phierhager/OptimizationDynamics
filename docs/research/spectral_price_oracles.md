# From Euclidean tensor prices to an optimization oracle

16 December 2026, cycle 15. Primary-source reconstruction and an elementary
consequence, with no novelty or performance claim. Source: OpenAI,
*Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Theorem 6.1,
its proof and the subsequent seminorm/contraction discussion, printed
pp. 27–29. The pinned source bytes are recorded under OAI-EG in sources.json.

## The established interface

Assume a spectral flat in every finite dimension over a field F. For every
real Hilbert space K, Theorem 6.1 constructs a compatible spectral price
system. For each nonzero finite tensor T with r legs of dimensions d_i,
the placement function H(T;x_1,...,x_r) is jointly convex, homogeneous for
nonnegative scalings, and invariant under labeled congruences. Wire prices
equal Hilbert distance. The paper's later flat-existence theorem supplies
the hypothesis over every field.

Set b_i=log_2 d_i. Equation (6.1) is the transport bound

\[
 |H(T;x)-H(T;y)|\le\sum_i b_i\|x_i-y_i\|.
\]

The proof first uses dimension-dependent price systems H_N. It compares a
finite family of congruent placements by a Gaussian map, bounds price
variance, and replaces the map by its polar isometry. A subnet in a compact
product then gives a single limiting price system for all comparisons.
Convexity, homogeneity and the transport bound pass to the limit. The final
price is a seminorm on K^r modulo common translation. Convex combinations
of orthogonal maps show H(T;Lx)<=||L||H(T;x) for bounded linear L.

These are statements about existence and geometry. The stated construction
does not provide a finite algorithm with certified evaluation error, a
subgradient routine, or an approximation modulus for the final subnet.
An efficient oracle cannot be inferred merely from convexity.

## Centered transport and precision

**Established consequence.** For every v in K,

\[
 |H(T;x)-H(T;y)|\le\sum_i b_i\|x_i-y_i-v\|.
\]

Indeed, translate every y_i by v. The price is unchanged, and (6.1) applies.
Taking the infimum over v gives the corresponding quotient-space bound.
If all placement errors equal one common vector, this upper bound is zero,
as congruence invariance requires. Trivial legs have b_i=0.

This gives a concrete link to the existing robust precision architecture:
placement errors should be measured after removing their common-translation
component. Given certified coordinate radii, the original weighted transport
bound also gives a conservative scalar error budget. The weights log_2 d_i
need certified numerical bounds when dimensions are not powers of two.
Neither the elementary centering argument nor generic convex optimization
is claimed as a discovery.

## Required computational input

An algorithmic tensor-price optimization result must specify a finite tensor
encoding, an evaluable choice of price system, a value or subgradient oracle,
its error guarantee and its bit/computation cost. The feasible placements
and their quotient-space radius also need a finite representation. These
requirements precede a resource-aware convergence comparison.

Shared-label diagonals have the explicit mean-width formula in Theorem 1.1;
general tensor prices need additional computational work. The next comparison
should start with a tractable tensor class and a certified oracle, then test
whether its geometry improves an existing optimization bound. No general
tensor-to-optimizer reduction, efficient oracle, or arithmetic-height transport
is established by the present source reading.

Cycle 16 supplies the proposed structured-class step: [planar shared-label
selection](mean_width_selection.md) has a finite rational approximation
oracle, a complete written selection guarantee and an independently audited
cost comparison. The general-tensor oracle requirement above remains open.
