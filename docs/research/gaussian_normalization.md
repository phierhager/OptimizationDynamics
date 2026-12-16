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

The abstract common-radical cost factorization also follows directly from
c(P) and the integer lengths sqrt(N(z_i-z_j)/c(P)); it does not require a
Gaussian coordinate realization. Gaussian division additionally supplies
an integer frame and its proved coordinate-height property. A weighted
distance-content solver retaining the original geometry is a further
arithmetic control to implement and compare. The measurements below do not
establish an advantage over that unimplemented control or optimality among
arithmetic algorithms.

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

## Certificate algorithm and numerical contract

`research/spectral_precision/gaussian_oracle.py` implements this reduction
using the existing count-frontier engine. Its independent checker,
`verify_gaussian.py`, imports neither the Gaussian producer nor its frame
planner. It replays every Euclidean division, checks strict norm decrease,
recomputes the squared-distance content, and verifies each integral quotient.
The optional orientation receipt uses rational points of the unit circle;
the checker verifies its integer multiplier a and positive denominator L
with N(a)=L^2, all transformed points, and every attempted separating normal.
The existing count checker verifies path dominance and feasible upper hulls.

Every closed integer-coordinate polygon with integral edge lengths has
even perimeter: modulo two, an edge length d satisfies
d=d^2=dx^2+dy^2=dx+dy, and coordinate increments telescope around the polygon.
Thus its half-perimeter K is an integer. On an accepted frame the checked
optimal price for each quota is represented as

\[
    K\sqrt{N(g)}/(SL).
\]

The checker confirms exactness of every distance in the integer edge matrix,
as well as the parity of each selected perimeter. Consequently the selected
subsets are optimal for the original rational input at every quota. This
claim uses the finite polygon certificate and its independent executable
checker; the complete enumeration program is not Lean formalized.

For ordinary interval output, a single pair of integer inequalities

\[
 u^2\le N(g)2^{2t}<(u+1)^2
\]

encloses the shared radical. Choosing the least nonnegative t with
K_max/(SL 2^t)<=epsilon gives all output intervals width at most epsilon.
A perfect-square radical instead gives an exact rational scalar. An explicit
algebraic-output mode returns the exact factored representation without a
numeric interval; it does not promise zero-error rational output for an
irrational answer. The implementation caps scalar precision at 512 bits and
recognition at 64 distinct exact sites, and rejects unsupported exact requests.
Positive-tolerance recognition failures retain their receipt and run the
unchanged uniform solver on the original instance.

For m distinct sites with cleared B-bit integer coordinates, recognition
uses O(mB) nearest-quotient Gaussian divisions and O(m^2) squared-distance
and integer-square-root tests. These are operation counts with integer
arithmetic costs still dependent on B. The orientation search has at most
ten precision candidates and retains all attempted point tests. The existing
quota dynamic program and full certificate costs are additional. Zero extra
edge bits leave positive coordinate, edge-unit, scalar-output and proof
storage costs; no algorithm-independent bit-complexity improvement follows.

## Reproducible resource experiment

This ledger fixes the earlier Gaussian implementation. The later
[weighted-geometry comparison](height_budget_frames.md) supplies a stronger
distance-only arithmetic control and separates its benefit from Gaussian
coordinate realization.

The [saved ledger](../../research/spectral_precision/results/gaussian_resources.json.gz)
contains 90 complete fresh-process jobs: five policies, six fixed inputs and
three cyclically ordered repetitions. The policies are raw uniform,
witness-driven refinement, uniform with rational orientation, primitive
Gaussian normalization, and Gaussian normalization with rational orientation.
Both inherited and lexicographically reselected anchors are included for
16- and 32-site circles multiplied by 1+i. Pell and generic-cloud inputs
retain failed arithmetic recognition. Circle tolerance is 2^-80; negative
cases use 1/64. All 1,995 quota certificates pass independent admission.

The following medians compare the orientation-aware uniform control with
the oriented Gaussian policy. Bytes are the complete compact JSON proof
plus independent resource audit; times include imports, generation,
recognition, orientation, every solve, scalar precision, verification and
serialization. Parent re-audits and installation are excluded.

| Input | Control seconds | Gaussian seconds | Control proof bytes | Gaussian proof bytes | Gaussian edge / scalar bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16 sites, inherited anchor | 0.124804 | 0.094092 | 43,439 | 18,740 | 0 / 91 |
| 16 sites, reselected anchor | 0.084973 | 0.085572 | 42,701 | 20,509 | 0 / 91 |
| 32 sites, inherited anchor | 0.276687 | 0.236103 | 261,262 | 97,435 | 0 / 96 |
| 32 sites, reselected anchor | 0.178814 | 0.195753 | 259,461 | 114,326 | 0 / 96 |
| Pell, 20 sites | 0.088519 | 0.090065 | 40,807 | 42,323 | 10 / 0, fallback |
| Cloud, 17 sites | 0.079525 | 0.079588 | 17,820 | 19,048 | 10 / 0, fallback |

On the four accepted instances, full proof bytes fall 51.97–62.71 percent.
The internal edge-unit magnitude falls from 95–102 bits in the oriented
control to 11–23 bits. One shared scalar root still needs 91 or 96 fractional
bits. Runtime wins occur on two of four accepted instances, with median
ratios 1.326 and 1.172; the other two accepted cases and both rejection cases
are slower. The three observations are shared-host measurements without
confidence intervals. All observations, including substantial variation
on the inherited-anchor cases, remain in the ledger. No general runtime,
energy, physical-network, industrial or published-solver superiority follows.

The primitive frame also exposes a deterministic resource tradeoff. On the
32-site reselected-anchor instance it uses 15-bit maximum coordinates and
28,405 labels over eight roots. Rational orientation increases coordinate
height to 23 bits and reduces the work to 4,960 labels over one root. Its
complete median time falls from 0.499598 to 0.195753 seconds. Both use zero
extra edge bits and certify exact selections. Thus the proved coordinate
minimum does not minimize this dynamic program's work.

The immutable implementation checkpoint is
`98093308a54b116db40d74d3866b08ec34764063`; fourteen source files are hashed
and checked against both that commit and the working sources. The compressed
ledger is 10,578,222 bytes with SHA-256
`70108ac348211f5413f059e633466061fa7be1fb52ef8d2f95e24eb78647a335`.
The uncompressed JSON is 179,937,000 bytes with SHA-256
`a8398f43582026e84371e8a031d2e7d721a96e72b80f65eb2c8e3da5544ce8e6`.

```sh
python -m unittest discover -s research/spectral_precision -v
python research/spectral_precision/audit_resources.py
python research/spectral_precision/audit_gaussian_resources.py
# Regenerate measurements only when intentionally replacing this experiment:
python research/spectral_precision/benchmark_gaussian.py
```

## Formal proof evidence

The mathematical sources are pinned at
`01aff6608282473a80250e11dbb634596fbd7f2e` and have permanent identities:

| Declaration | Theorem ID |
| --- | --- |
| `GaussianInt.norm_gcd_eq_triangle_content` | `ODR-5f1be1dfe5715418b2e31ec0479921df` |
| `GaussianInt.norm_fold_gcd_eq_content` | `ODR-ba7f5acfb3fd569bb52b72a2b11dc089` |
| `GaussianInt.primitive_coordinate_height_minimal` | `ODR-3a3692a2462050afb5fd2d984489cc36` |
| `GaussianInt.coordHeight_le_mul` | `ODR-9937e53d12085ab794e2ab7fa19786cc` |

Native Lean replay passed for both Gaussian modules. A lean4export export of
`OptimizationDynamicsTest.GaussianContent` passed independent Nanoda checking:
249,779 declarations, no type errors. Exported unused `sorryAx`,
`Lean.ofReduceBool` and `Lean.ofReduceNat` were skipped; the project axiom
audit separately requires only `propext`, `Classical.choice` and `Quot.sound`.
The export and checker revisions are respectively
`076e8e57707e813375e8f9da8bf989799ace9680` and
`7aa17cf6d5aca6a298db935f5a317076db2d1e25`.

The complete local quality gate passes: 4,562 Lean build jobs with warnings
treated as errors, environment linting, all minimal-import checks, 635 Lean
headers, and the 9,255-declaration/530-module standard-axiom audit. Citation
and pin checks cover 932 provenance records, 779 headline declarations and
668 pinned statements. Fresh registry verification preserves all 859 main
IDs and 1,209 main proof revisions; that checkpoint's catalogue had 889 IDs and
1,239 revisions. The three review/publication ledgers are byte-identical.
All 159 Python tooling tests and 207 research tests pass, together with the
30 saved-artifact checks from the existing research workflows and both
arithmetic resource ledgers. These checks establish the stated formal and
finite experimental evidence; external priority and broad resource
optimality remain open.
