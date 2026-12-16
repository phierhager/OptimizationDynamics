# Coordinate-bit budgets and exact weighted geometry

This development separates integer coordinates, integer objective weights,
root enumeration and numerical output in the planar quota model. The
Gaussian norm-content and primitive-height results remain those of
[Gaussian normalization](gaussian_normalization.md). Mathematical priority
of the finite-search composition is unresolved; its norm inequalities,
binary-size bounds, Bézout argument and path recurrence are classical.

## A complete finite multiplier bound

For a Gaussian integer z, write H(z)=max(|Re z|,|Im z|), and let B(z) be
the binary length of H(z), with B(0)=0. If z is nonzero and
B(a z)<=B(z)+s, then

\[
 \boxed{N(a)<2\bigl(2^{s+1}\bigr)^2.}
\]

`GaussianInt.norm_lt_of_coordSize_budget` proves this inequality for every
nonnegative integer s. The proof uses H(z)^2<=N(z)<=2H(z)^2 and the binary
size implication H(a z)<2^(s+1)H(z). Norm multiplicativity and cancellation
of the positive N(z) give the result. The source is independently importable
as `ForMathlib/NumberTheory/GaussianInt/HeightBudget`.
Its permanent identity is `ODR-5c60bb721eb35580904f500baab26603`, with
mathematical source commit `d2d542e2147e1883d9ebd1638a7370284599526d`.

Let q_i be a primitive anchored integer frame, with an explicit witness
sum_i c_i q_i=1. Any complex similarity y_i=alpha q_i with all y_i Gaussian
has alpha=sum_i c_i y_i in the Gaussian integers. Choose a point attaining
the largest coordinate bit length B. The boxed inequality therefore bounds
every nonzero similarity multiplier producing a frame with at most B+s
coordinate bits. The same argument applies to reflected frames, since
conjugation preserves coordinate height and the conjugated coefficients
give a primitive witness.

For s=0 there are exactly 20 nonzero Gaussian multipliers of norm less than
8. For s=1 there are 96 of norm less than 32. Including both orientations
gives 40 and 192 candidate frames. These covers are independent of the
number and height of the input points. Unit and norm-two multipliers alone
are incomplete: multiplication by 2+i sends (9,3) to (15,15), preserving
its four-bit maximum coordinate. The primitive frame {(1,0),(9,3)} permits
this norm-five multiplier without increasing its largest coordinate bit
length.

`budget_frames.py` enumerates the complete finite cover, keeps every
candidate's bit height, anchor rank, component payload and admissibility,
and selects the least anchor rank under the budget. A Gaussian Euclidean
trace supplies explicit Bézout coefficients; `verify_budget.py` checks their
sum, independently enumerates the cover and verifies the selected minimum.
The universal norm bound is Lean checked. The finite enumeration and
individual frame certificates are checked by the executable validator;
they are not presented as a complete Lean formalization of that validator.

## Exact lower and upper root counts

The existing path kernel explores roots from zero through the mandatory
anchor's lexicographic index. Thus it uses index+1 roots. Complete candidate
coverage proves minimum root counts within the stated integer-frame budget:

| Reanchored common-radical input | Minimum coordinate bits | Minimum roots at that budget | Minimum roots with one additional bit |
| --- | ---: | ---: | ---: |
| 16 sites | 10 | 3 | 1, at 11 bits |
| 32 sites | 15 | 7 | 1, at 16 bits |

Both orientations are included. Excluding reflection would incorrectly
report eight roots for the second fixed-budget search. The primitive-height
theorem establishes the minimum initial coordinate bit length; the finite
cover establishes the root minima. The chosen one-extra-bit frames give
matching upper witnesses. Every quota selection remains exact.

This is a representation/work separation for the specified coordinate-based
lexicographic path kernel and integer anchored similarity frames. It is not
a lower bound for unrestricted optimization algorithms, arbitrary encodings,
or algorithms that store an independent projection direction. The cost of
enumerating and certifying the finite cover is additional work.
Minimizing this root count also need not minimize total labels, runtime,
verification or memory. Projection-based rooting is an additional classical
baseline to implement before extending any optimality interpretation.

Native Lean replay of `HeightBudget` passes. The
`OptimizationDynamicsTest.GaussianHeightBudget` closure also passes
independent Nanoda checking: 249,489 declarations, no type errors. Exported
unused `sorryAx`, `Lean.ofReduceBool` and `Lean.ofReduceNat` were skipped;
the project audit separately allows only the three standard mathematical
axioms. The export/checker pins remain those of the Gaussian normalization
experiment.

## Distance-content and joint controls

For cleared original offsets z_i and c=gcd(N(z_i-z_j)), test whether every
N(z_i-z_j)/c is a square. This test and the shared-radical factorization
need no Gaussian gcd. A weighted path solve can retain the original integer
coordinates and use exact integer costs

\[
 d_{ij}=\sqrt{N(z_i-z_j)/c}.
\]

A closed polygon of integer cost C then has physical half-perimeter
C sqrt(c)/(2S), where S cleared the rational offsets. Original coordinates
govern orientation, containment and ordering; reduced weights govern path
costs. `content_oracle.py` instantiates the existing frozen recurrence in a
separate planning context and leaves its code and global planner unchanged.
`verify_content.py` independently checks normalized distances, all dominating
label transitions, quota upper witnesses, scalar intervals and resources.

The joint route also uses a primitive Gaussian coordinate frame. Rational
orientation of that frame previously multiplied all edge costs by its length
denominator L. Exact weighted geometry removes that factor from every edge
and label cost. A height-budget multiplier a instead uses the squared factor
N(a), which is checked directly; no additional numerical radical is needed.
The original scalar sqrt(c) and output tolerance remain separate resources.

The controls include original and oriented distance-only geometry, the
previous Gaussian policies, joint normalized weights, and both complete
height-budget searches. Arithmetic recognition failures retain their receipt
and invoke the existing uniform fallback on the unchanged input. Algebraic
output and ordinary numerical intervals retain different contracts. Every
recognition step, candidate, failed fallback, output root, proof byte and
verification cost must be retained in measurements.
