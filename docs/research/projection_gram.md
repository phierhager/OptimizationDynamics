# Independent projection order and signed-Gram geometry

The coordinate/root-count bound in [the bit-budget study](height_budget_frames.md)
applies to coordinate-realized lexicographic ordering. A classical support
direction supplies a stronger control: retain the integer coordinates and
order their indices by a separate projection. This distinction matters when
interpreting a representational bound as a computational limitation.

## Ordering without rewriting stored coordinates

For a strict convex-hull vertex at the mandatory anchor, sum the two adjacent
inward edge normals and divide the resulting integer direction v by the gcd
of its components. Every other point has positive dot product with v.
Ordering by (dot(v,z),det(v,z)) makes the anchor first, so the existing path
recurrence has one root. The recurrence's geometric predicates still use
the original coordinates. Interior and collinear cases retain a checked
axis-order control instead of assuming strict separation.

The independent checker transports the certificate through
T(x,y)=(v_x x+v_y y,v_x y-v_y x), whose determinant and squared-length scale
are N(v)>0, then invokes the existing weighted-path checker. This reuses its
dominating-label proof without changing the old engine or checker sources.
The transport is temporary checker work, not a rewritten producer frame.

Stored-coordinate height, sort-key height and checker-coordinate height are
separate counters. In particular, one root with unchanged 10- or 15-bit
Gaussian coordinates does not imply unchanged intermediate or verification
precision. This projection control bypasses the earlier coordinate-realized
domain; it does not contradict the theorem proved for that domain.

## Integral signed-Gram frames

Clear rational offsets by S, denote them z_i in the Gaussian integers, and
let c be the gcd of their squared distances, including the anchor. The
norm-content theorem gives a Gaussian gcd g with N(g)=c. Since every
z_i=g q_i, the Hermitian product z_i conjugate(z_j) is c times a Gaussian
integer. Thus c divides both its real and imaginary parts. The new lemma
`GaussianInt.pointContent_dvd_mul_star` formalizes this divisibility.

Choose a nonzero reference z_r of smallest norm, breaking ties by receiver
index. Without computing g, form the integer coordinates

\[
 R_i=\bigl(\operatorname{dot}(z_i,z_r)/c,
            \det(z_r,z_i)/c\bigr).
\]

Write n_r=N(z_r)/c. Norm multiplicativity gives

\[
 N(R_i-R_j)=n_r\,N(z_i-z_j)/c.
\]

The existing integer cost d_ij=sqrt(N(z_i-z_j)/c) therefore has the checked
metric factor n_r in this new geometry. All selected physical prices retain
the single scalar sqrt(c)/(2S) times integer perimeter. The construction
uses ordinary integer arithmetic and a reference product per point, without
a Gaussian gcd. The implementation also removes the ordinary coordinate
gcd d from R and checks that d² divides n_r, leaving metric factor n_r/d².
Indeed the Gaussian gcd of the raw R_i has norm n_r, so a common real
divisor has its square dividing n_r. An ordinary real-coordinate-gcd frame
of the original offsets is retained as a cheaper competing normalization.

There is also a classical reference-product interpretation. Let
P_i=z_i conjugate(z_r) and let D be the ordinary integer gcd of all real
and imaginary components of P. Since c divides those components, D=c d,
so the stored frame R_i/d is exactly P_i/D. Thus ordinary product and gcd
arithmetic alone can construct this scale-invariant geometry. Content is
used here to certify the integer metric factor and normalize objective
costs; the coordinate construction does not establish a uniquely Gaussian
algorithmic advantage. The measured implementation computes c first for
the objective and then removes d; this identity is a mathematical control,
not an additional timed implementation.

`GaussianInt.pointContent_image_mul` proves c(aP)=N(a)c(P). Consequently
R_i is invariant under multiplication of every offset by a common nonzero
Gaussian integer a: its numerator and denominator acquire the same factor
N(a), and the chosen reference index is unchanged. This removes arbitrarily
large common complex factors from subsequent geometric predicates. Input
processing, content calculation, metric verification and large numerical
outputs still depend on the original bit height.

More precisely, fix the integer offsets, their receiver labels and a nonzero
content. Multiplication by any nonzero Gaussian integer preserves the
reference index, normalized Gram frame, metric factor and projection. On
the accepted common-radical class it therefore preserves the entire inner
path certificate, including every integer edge cost and retained label.
The normalized geometric work is independent of the common factor's bit
height. This is a direct algebraic invariance argument, not a proof that
the complete Python program has constant bit complexity. Its input and
recognition receipt still grow. For ordinary interval output with fixed
absolute tolerance, the root's integer magnitude also grows even when its
fractional-bit budget remains fixed. The Lean lemmas establish the two
algebraic inputs; the full executable transformation is checked separately.

The two new lemmas are classical algebraic consequences of the norm-content
identity, norm multiplicativity and finite-gcd calculus. No originality is
claimed for that normalization calculus or for support-direction ordering.
These controls are used to test algorithmic interpretations of the earlier
arithmetic connection.

Their permanent identities are `ODR-499c0878fe335960831096236b63f6fb`
(`pointContent_dvd_mul_star`) and `ODR-91834193de6b590882592ae6b1f4f119`
(`pointContent_image_mul`). Both proofs are committed at
`7e857a7c3db118991941a2b1e552965b0538029c`; the registry classifies them as
literature formalizations with originality not claimed.

## A dimension-three obstruction

The full-content divisibility is specific to the integer plane. In three
dimensions take z=(1,1,0) and w=(1,0,1). Their two squared norms and squared
difference are all two, while dot(z,w)=1. Dividing their Gram matrix by c=2
produces an off-diagonal half-integer. `GaussianGram.lean` checks the complete
numerical counterexample. No integral-frame conclusion in higher-dimensional
spectral spaces follows from the planar result.

## Controlled experiment

The fixed comparison uses six policies: the previous oriented distance and
joint Gaussian controls, and independently projected original, real-gcd,
Gaussian and signed-Gram frames. Four common-radical examples retain both
anchor conventions. Three additional 32-site cases multiply the reselected
anchor instance by

\[
 a_L=(2^L+1)+i(3\,2^L-1),\qquad L=128,512,2048.
\]

The two components are coprime: their combination 3 Re(a_L)-Im(a_L)=4 and
Re(a_L) is odd. Ordinary coordinate gcd cannot remove this growing common
complex factor. Gaussian and signed-Gram controls both remove it from their
geometric coordinates. Pell and generic-cloud recognition failures remain
negative controls with their complete uniform fallback work.

All methods use the same frozen path recurrence. A certificate digest
expressed in original receiver identifiers compares normalized edge costs,
retained labels and quota profiles. Matching digests control for the actual
path work instead of treating the number of roots as a sufficient proxy.

Every run includes generation, preprocessing, projection, the oracle,
independent checking and proof serialization. Numerical output magnitude is
charged through numerator, denominator and root-unit bit heights; a constant
fractional root budget must not conceal growing integer output size. All
negative observations and complete certificates must be retained. Published
geometric alternatives and applications remain separate validation gaps.
The inherited `gcd_divisions` counter counts traced Gaussian divisions;
ordinary integer gcd work is included in complete time. Installation, Lean
setup, parent re-audits and aggregate archival gzip are outside worker times.

## Complete matched measurements

The saved ledger contains 162 fresh-process jobs: nine inputs, six policies
and three cyclic repetitions. All 4,122 quota certificates pass independent
admission; 126 jobs certify exact selections on the seven accepted inputs.
The 36 negative-control jobs retain the complete uniform fallback. The four
original common-radical cases use absolute tolerance 2^-80. The three scaled
cases and both recognition failures use 1/64. Comparisons below and in the
figure use the same tolerance 1/64 throughout.

All six controls have identical normalized edge, path-label and quota-profile
digests on every accepted input. The three large-factor cases also match
the unscaled 32-site intrinsic digest. Thus every row below has one root,
4,960 labels and the same exact selection problem. Complete median seconds
and the largest case's full proof size are:

| Control | L=128 seconds | L=512 seconds | L=2048 seconds | L=2048 proof bytes | Stored / checker bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Oriented distance | 0.274671 | 0.757379 | 5.695858 | 449,309 | 6190 / 6190 |
| Joint Gaussian | 0.194598 | 0.195171 | 0.273818 | 254,163 | 23 / 23 |
| Projected distance | 0.250415 | 0.364768 | 2.286670 | 289,868 | 2067 / 4124 |
| Projected real gcd | 0.205703 | 0.381689 | 2.453409 | 289,828 | 2065 / 4122 |
| Projected Gaussian | 0.199206 | 0.202696 | 0.216260 | 253,950 | 15 / 23 |
| Projected signed Gram | 0.211062 | 0.214921 | 0.205052 | 211,066 | 20 / 33 |

At L=2048, signed Gram is 11.15 times faster than projected distance and
uses 27.18 percent fewer bytes than the smaller of the two direct projected
proofs. Both Gaussian and Gram normalization avoid growing geometric
coordinates. Gram uses 16.89 percent fewer proof bytes than projected
Gaussian, but its stored and checker coordinates are larger. These are
resource tradeoffs between the implemented controls; the classical
reference-product identity precludes attributing all scale removal to a
new Gaussian arithmetic algorithm.

There is no uniform runtime win. At L=128 Gram is slower than projected
real gcd; at L=128 and L=512 it is slower than projected Gaussian. On the
unscaled reanchored 32-site case, at its separate 2^-80 tolerance, Gram takes
0.195865 versus 0.163804 seconds for joint Gaussian. All repetitions and
regressions remain in the ledger. The largest case's sampled worker VmHWM
ranges from 16,379,904 to 16,580,608 bytes across controls; no consistent
memory reduction is claimed.

At L=2048, all six methods still read 2,067-bit cleared coordinates and
produce interval numerators of 2,089 bits. The shared root units use 2,074
bits although their fractional budget is only 22. Invariant small geometry
therefore does not remove large input, numerical-output or preprocessing
costs. The results are three observations on a shared virtual host, with
no isolation or confidence intervals and no measured energy or physical
communication. Published geometric implementations and applications are
not part of this comparison; no external-solver or general optimizer
superiority is established.

![Matched complete time, proof size and checker bit heights](../../research/spectral_precision/figures/projected_gram_resources.svg)

## Reproduction and proof evidence

The immutable timed implementation checkpoint is
`3b20c315e20c0ee96a34f1ddbd342ae2d4c831a4`. Its closure binds 23 Python files
and four supporting Lean sources. Earlier experiment files retain their
previous bytes. The compressed ledger is 5,706,286 bytes, SHA-256
`97a398e829e61fce795ddfa15a38b0dbdfae9a7ebdde97fb634e7237b61df8b1`.
The raw JSON is 117,394,922 bytes, SHA-256
`bc116187e63743c3bf48b93356bcd5dae89a0485c7a1d58625be1dbc92b44580`.

```sh
python -m unittest discover -s research/spectral_precision -v
python research/spectral_precision/audit_projection_resources.py
```

The independent auditor checks the immutable source closure, every
mathematical certificate, original receiver labels, numerical tolerance,
proof bytes and digests, complete clocks, sampled-memory scope and repeated
medians. The driver `benchmark_projection.py` intentionally regenerates the
experiment; the optional plot requirements and `plot_projection_resources.py`
reproduce the figure.

The complete local library quality gate passes 4,567 Lean build jobs with
warnings treated as errors, 639 Lean headers, environment linters and minimal
imports. The axiom audit covers 9,271 project declarations in 532 modules
using only `propext`, `Classical.choice` and `Quot.sound`. All 935 provenance
records, 782 headline titles and 671 pinned statements are consistent.
Registry validation preserves 892 identities and 1,242 proof revisions;
native kernel replay and independent Nanoda checking of the
`GaussianGram` proof closure pass 249,778 declarations. This is independent
checking of that closure, not a full formalization of the Python optimizer.
The export permits `Lean.trustCompiler` for imported meta support; project
theorem dependencies remain restricted by the separate three-axiom audit.
All 159 tooling tests and 234 research tests pass, including the 50 arithmetic
tests for independent subset prices, fallback behavior, scale invariance and
forged resource evidence. The earlier saved research certificates and all
three preceding arithmetic resource ledgers also pass their validators.
