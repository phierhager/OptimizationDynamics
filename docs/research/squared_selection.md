# Exact products before root-interval refinement

The [true-cost onefold filter](robust_selection.md) proves domination by
signed intervals, identical-term cancellation and checked proportional-root
identities. A nonzero difference may still exhaust its interval precision.
The versioned extension checks two remaining terms by exact integer products
before asking for finer roots. This is classical scalar algebra applied to
the existing quota certificates; originality of the specialized composition
remains unassessed.

## Exact two-term order

For a,b,q,r>=0, monotonicity of squaring on nonnegative reals gives

\[
 a\sqrt q\le b\sqrt r
 \quad\Longleftrightarrow\quad a^2q\le b^2r.
\]

`Certificates.RadicalOrder.weighted_sqrt_le_iff` proves this equivalence in
Lean using the pinned Mathlib square-root identities. Negative weights
cannot be squared without attending to signs; a regression example rejects
that extension.

After subtracting the two paths' squared-length multisets, the new filter
uses this equivalence only when precisely one positive and one negative
coefficient remain. It forms both integer products, records their bit sizes,
and proves or rejects that domination. Known negative differences cannot
be turned into exact-selection claims. Other comparisons retain the earlier
signed bounds, proportional-root equality filter and accuracy fallback.
The producer and independent checker implement the coefficient construction
and product ordering separately; neither uses approximate equality or
factorization.

Each path uses at most m directed edges and each positive squared norm is
at most N. A remaining coefficient has magnitude at most m, so each weighted
product is at most m²N. The receipt records the actual maximum product bit
length and the conservative bound bit_length(m²N), alongside every comparison
and both producer/checker product counts. These are additional integer
resources. A decision with zero extra fractional bits still reads and
processes the complete input integers.

## A sharp threshold for the interval control

For natural x and every integer t>=1, the new Lean characterization is

\[
 \left\lfloor t\sqrt{x^2+1}\right\rfloor+1
 \le \left\lfloor t\sqrt{x^2+4}\right\rfloor
 \quad\Longleftrightarrow\quad x<2t.
\]

If t<=x, the first floor is xt. Squaring its successor reduces separation
to 2xt+1<=4t², which for positive integer t is equivalent to x<2t.
If t>x, write n for the first floor. Then n<=t² and
n²<=(x²+1)t², hence (n+1)²<=(x²+4)t²; separation holds in that case too.
This proves both directions, including the equality boundary x=2t.

Consequently, for 2^H<=x<2^(H+1), the dyadic test with t=2^p succeeds
exactly when H<=p, with no upper restriction on p. This extends the earlier
power-of-two fixture and gives a common first-gap threshold throughout an
entire magnitude band. The characterization uses elementary integer-root
inequalities; its exact mathematical priority remains unassessed.

Anchor zero and receivers (x,1),(x,2) realize the two irrational singleton
distances for x>=1. Their half-open perimeter comparison is exactly the
displayed predicate, since each segment contributes two nonexact directed
edges. The between-receiver edge has length one, so the anchored distance
content is one: common-factor normalization cannot remove this near tie.
Comparing 4(x²+1) and 4(x²+4) orders the two segment perimeters immediately.
The interval threshold therefore does not lower-bound every exact comparison
or every optimizer. Input, integer products, high-precision numerical roots
and ordinary output remain charged.

## Versioning and falsifiable checks

| Formal interface | Permanent theorem ID | Originality assessment |
| --- | --- | --- |
| Nonnegative weighted-root order | ODR-5a7041913f045c39ba600d42876784ec | Classical; not claimed |
| All positive integer-scale interval thresholds | ODR-50c73aea28945f40a2448ba910aaa47f | Exact scoped characterization; priority unassessed, confidence low |
| Full dyadic-band first-gap characterization | ODR-1086829117065da8b9cd80ae6115c390 | Routine corollary/generalization; priority unassessed, confidence low |

Three adaptive policies start at zero bits, eight bits or the earlier
intrinsic word allocation. A fourth control performs one full-accuracy
solve followed by the same true-cost certification, so repeated refinement
is not the only baseline for exact selection.
Whenever a v2 decision matrix already has the same metric factor and
fractional precision as the numerical output, both producer and checker
reuse its roots. Reused roots and additional root calls are counted
separately. In particular the full-accuracy near-tie control reuses all
three pairwise roots. This established matrix-reuse optimization prevents
charging that control for unnecessary numerical recomputation.
Their certificates use `robust-selection-v2`;
the original policies retain `robust-selection-v1`, identical proof payloads
and historical source revisions. The checker rejects a policy under the
wrong protocol and reconstructs every new product counter and bit bound.
Both versions share the same onefold kernel and numerical-output code.

Independent exhaustive subsets check rational clouds. Additional tests
cover both signs, exact proportional equality, band endpoints, repeated
receiver locations, high integer bit heights, incorrect protocol claims and
forged product accounting. Unresolved multiradical comparisons still need
the accuracy fallback; two-term order is not a general radical sign oracle.
The component Lean theorems do not formalize the complete planar enumeration
or Python controller.

The computational comparison must include the original seven controls,
all four versioned policies, all refinement history and full-worker checking and
serialization. High-multiplicity near-tie inputs test whether fewer precision
replays pay for the additional product comparisons. Feasibility alone does
not establish lower complete runtime, global precision or energy use.

    python -m unittest discover -s research/spectral_precision -p test_squared_precision.py -v
