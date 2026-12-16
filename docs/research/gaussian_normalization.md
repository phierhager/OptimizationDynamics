# Gaussian content and arithmetic optimization frames

These norm-content and primitive-height statements are locally derived
research results. Their exact mathematical priority is unresolved. The proofs
use the classical Gaussian Euclidean algorithm, Bézout identities and integer
divisibility; these ingredients are not claimed as discoveries. All three
displayed theorem interfaces below have Lean proofs.

## Squared-distance content

Identify the integer plane with the Gaussian integers and let N(z)=z*conj(z)
be its nonnegative integer norm. For two offsets z,w, define

\[
 c(z,w)=\gcd\bigl(N(z),N(w),N(z-w)\bigr).
\]

**Triangle norm-content identity.**

\[
 \boxed{N(\gcd_{\mathbb Z[i]}(z,w))=c(z,w).}
\]

No integrality of the three Euclidean distances is assumed. For a finite
list of offsets z_i, include the anchor 0 and put

\[
 c(P)=\gcd\{N(z_i),\ N(z_i-z_j):i,j\}.
\]

**Finite norm-content identity.** If g is the iterated Gaussian gcd of the
offsets, then

\[
 \boxed{N(g)=c(P).}
\]

Repeated or zero offsets are allowed, and an all-zero configuration has
content zero. The definitions and proofs are in
`ForMathlib/NumberTheory/GaussianInt/Content.lean`.

Here is the divisibility argument. If an integer d divides N(z), N(w) and
N(z-w), polarization gives d | 2 dot(z,w). Lagrange's identity

\[
 (2\det(z,w))^2=4N(z)N(w)-(2\operatorname{dot}(z,w))^2
\]

then gives d^2 | (2det(z,w))^2, hence d | 2det(z,w). Expanding N(z-qw)
shows that d divides it for every Gaussian integer q. This property
propagates through Euclid's recursion. Conversely a common Gaussian divisor
has norm dividing all three squared distances.

For a finite set the same divisibility is preserved under Gaussian linear
combinations and under replacement of two generators by their gcd. The
proof maintains compatibility with every remaining offset. Taking the gcd
of all squared distances gives one divisibility; the final Gaussian gcd's
divisibility into every offset gives the other. This establishes the finite
identity without factoring the distances into rational or Gaussian primes.

## Primitive anchored frames

Call a finite integer frame q_i primitive when there are Gaussian integers
a_i such that sum_i a_i q_i=1. Define the coordinate height of one point as
H(q)=max(|Re q|,|Im q|), with the anchor fixed at zero.

**Simultaneous height minimality.** If alpha is a nonzero complex number
and y_i=alpha q_i are all Gaussian integers, then

\[
 \boxed{H(q_i)\le H(y_i)\quad\hbox{for every }i.}
\]

Indeed alpha=sum_i a_i y_i is itself a Gaussian integer. For a nonzero
Gaussian integer u, its norm satisfies
|Re u|+|Im u|<=N(u). Applying the induced maximum-coordinate bound to
conj(u)(u q)=N(u)q proves H(q)<=H(u q). This gives the asserted simultaneous
minimum. `primitive_coordinate_height_minimal` in
`ForMathlib/NumberTheory/GaussianInt/Height.lean` formalizes the result with
the finite Bézout witness explicit.

Gaussian gcd normalization supplies such a primitive quotient frame when
the configuration is nonzero. The ordinary Bézout characterization of a gcd
gives this consequence: divide g=sum_i a_i z_i and z_i=g q_i by g.
The coordinate-height theorem is relative to integer anchored similarity
frames; rational, algebraic, compressed and non-coordinate encodings are
outside its minimization domain.

## Height does not minimize total storage

For k>=1, take the primitive frame {0,(2^k,2^k),(1,0)}. Multiplication by
1+i changes it to {0,(0,2^(k+1)),(1,1)}. Maximum coordinate bit length grows
by one, while the sum of component magnitude bit lengths falls by k-1.
The physical similarity can be stored exactly using the constant factor
(1-i)/2. Thus even a height-minimal frame need not minimize a positional
coordinate payload. A sign bit per component changes both totals by the
same constant. Length tags and complete packet costs must still be charged
for any claimed wire or storage implementation.

This is a representation tradeoff at zero geometric error. It is not a
lower bound for arbitrary compression or a physical communication theorem.

## Exact optimization through a common radical

Clear rational coordinate-offset denominators by a positive integer S,
compute their Gaussian gcd g, and write z_i=g q_i. The content identity
permits a factorization-free recognition test:

\[
 N(z_i-z_j)/c(P)\quad\hbox{is an integer square for every pair.}
\]

If the test succeeds, every pairwise distance of the quotient frame q is
integral. The physical anchored half-perimeter obeys

\[
 W(\{z_i/S\})=\frac{\sqrt{N(g)}}{S}\,W(\{q_i\}).
\]

The same positive factor applies to every subset, so an exact integer-price
quota solve on q gives exact optimal selections at every original quota.
Only a single shared scalar factor needs numerical approximation for
ordinary interval output. This strictly enlarges the integral-distance
class: multiplying any integral-distance frame by 1+i makes all nonzero
distances irrational with the common factor sqrt(2).

Coordinate and scale heights, recognition, the scalar-root approximation,
certificate construction and verification remain resources. Zero extra
internal edge bits do not imply zero numerical-output bits. The all-quota
enumerator and its producing Python code are not fully Lean formalized by
the arithmetic statements above.

Orientation is another resource choice. A height-minimal primitive frame
can change the lexicographic rank of the mandatory anchor and increase the
number of convex-path roots explored by the existing solver. Experiments
must retain this effect and compare an orientation-aware baseline before
attributing a speed change to arithmetic precision alone.

## Literature comparison scope

Ju's `e213ips` v0.1.0, source revision
`94fd22ab98db6c59b2bb29427b886cac33449f6a`, supplies related exact
normalization and similarity software. Its README and `similarity.py` were
read. It uses a shared triangle-area characteristic and distance-matrix
signatures, including a complete factorial labeling classifier and an
incomplete gcd-normalized distance multiset key. Those invariants should
not be confused with the Gaussian ideal norm or the anchored coordinate
height used here.

The exact prior occurrence of the norm-content and height identities still
needs a primary literature comparison. Code searches and the absence of a
matching mathlib declaration do not establish novelty. Bibliographic leads
on integral point sets and their characteristics remain research leads
until their primary statements have been read.
