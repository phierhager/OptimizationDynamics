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

## Measured controls and a failed work proxy

The [saved weighted-frame ledger](../../research/spectral_precision/results/weighted_frame_resources.json.gz)
contains 144 complete jobs and 3,192 quota certificates: eight policies,
the same six inputs as the Gaussian experiment, and three cyclically ordered
fresh-process repetitions. All certificates, source bindings, clock phases
and byte counts pass independent admission. Seven arithmetic policies
certify exact selections on the four common-radical inputs; ordinary numeric
output still uses a 91- or 96-bit shared scalar interval. The uniform control
provides its existing approximate-selection guarantee.

The distance-only oriented control has the following observed medians and
complete proof sizes, including the independent resource audit:

| Input | Oriented uniform seconds | Distance-only seconds | Uniform proof bytes | Distance-only proof bytes |
| --- | ---: | ---: | ---: | ---: |
| 16 sites, inherited anchor | 0.112552 | 0.083760 | 43,514 | 17,514 |
| 16 sites, reselected anchor | 0.093183 | 0.079559 | 42,776 | 17,015 |
| 32 sites, inherited anchor | 0.206122 | 0.183059 | 261,337 | 94,717 |
| 32 sites, reselected anchor | 0.189491 | 0.184982 | 259,536 | 93,597 |
| Pell, 20 sites | 0.109605 | 0.101845 | 40,882 | 41,081 |
| Cloud, 17 sites | 0.086482 | 0.083092 | 17,895 | 18,243 |

On the four accepted cases, distance-only proof bytes fall 59.75–63.94
percent and observed complete-time ratios are 1.024–1.344. Both rejection
cases retain their recognition work and run uniform fallback with larger
proofs. Occasionally lower medians despite added work illustrate the timing
variation: these are three shared-host observations without confidence
intervals, not a causal speedup claim for those fallback cases. Setup and
installation are excluded; imports, construction, every candidate/query,
primitivity witnesses, scalar output, independent audit and serialization
are included in complete wall time. Parent re-audits are excluded.

The stronger control changes the interpretation of the earlier result.
Distance-only proofs are smaller than joint Gaussian proofs on all four
accepted cases. The dominant cost-normalization benefit does not require
Gaussian coordinate realization. Gaussian frames reduce coordinate height,
but their gcd receipts and preprocessing remain costs. Neither theorem
validity nor height minimality establishes Gaussian-specific runtime or
total-storage superiority.

Joint normalization still removes an avoidable cost inflation. On the two
reselected anchors, the earlier rational orientation multiplied edge and
label costs by 65 or 221. Joint weights reduce maximum edge-unit magnitude
from 17 to 11 bits and from 23 to 15 bits, preserving coordinates, roots,
labels and transitions. Complete proofs shrink 11.40 and 15.83 percent;
both corresponding median complete times are higher. Packet-format changes
also contribute to size: on inherited anchors, L=1 and all integer costs
are unchanged, so their smaller new packets are an encoding effect.

The 32-site reselected anchor exposes a separate failure of the root proxy:

| Policy | Coordinate bits | Edge-unit bits | Roots | Labels | Complete proof bytes | Median seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Oriented uniform | 17 | 101 | 1 | 4,960 | 259,536 | 0.189491 |
| Primitive Gaussian | 15 | 15 | 8 | 28,405 | 459,466 | 0.491716 |
| Oriented Gaussian | 23 | 23 | 1 | 4,960 | 114,401 | 0.191596 |
| Distance-only, original frame | 17 | 15 | 1 | 4,960 | 93,592 | 0.175667 |
| Distance-only, oriented frame | 17 | 15 | 1 | 4,960 | 93,597 | 0.184982 |
| Joint costs and frame | 23 | 15 | 1 | 4,960 | 96,290 | 0.202457 |
| Complete fixed-bit search | 15 | 15 | 7 | 44,730 | 654,994 | 0.670955 |
| Complete one-extra-bit search | 16 | 15 | 1 | 4,960 | 102,806 | 0.181581 |

Reducing eight roots to seven increases labels from 28,405 to 44,730 at the
same coordinate and edge bit heights. Minimizing roots is therefore not a
sound substitute for minimizing total path work. One extra bit attains the
proved one-root minimum, but its complete search and primitive witness
still make a larger proof than the distance-only control.

![Root count, labels, complete proof size and observed wall time](../../research/spectral_precision/figures/weighted_frame_resources.svg)

All integer observations and all three timings per policy remain in the
ledger. No consistent memory, energy, physical-network, published-solver or
industrial improvement is established. The existing kernel, scalar cost
factorization, interval arithmetic and convex geometry are credited as
established ingredients. Mathematical priority of the scoped bit-budget
composition remains unassessed.

The immutable implementation checkpoint is
`b79e18f372311f2f5702cef91415581cb42d184d`, binding nineteen Python files
and three supporting Lean sources. The compressed ledger is 4,905,369 bytes,
SHA-256 `eb1903dc98baea42c063836f2e8931db0ee53985109a4c6e955a80be0106c145`.
The uncompressed JSON is 143,701,482 bytes, SHA-256
`120c2b85838265f6f6ccd2368f50d6cd0ce7580e07a58b066f7eb8c9b8a582f4`.

```sh
python -m unittest discover -s research/spectral_precision -v
python research/spectral_precision/audit_weighted_resources.py
```

The driver `benchmark_content.py` regenerates timed observations only when
intentionally replacing this experiment. Figure reproduction uses the
optional `requirements-plot.txt` pin and `plot_weighted_resources.py`; the
independent certificate checks use only the Python standard library.

The complete local quality gate passes: 4,565 Lean build jobs with warnings
treated as errors, 637 Lean headers, environment linting, all minimal-import
checks, and 9,264 declarations in 531 modules using only the standard axioms.
Citation, headline and pin counts are 933, 780 and 669. Fresh registry
verification covers 890 IDs and 1,240 proof revisions; all 889 preceding
records and all 859 main IDs/1,209 main revisions remain unchanged. Every
proof commit is reachable, and the three review/publication ledgers are
byte-identical. All 159 Python tooling tests and 222 research tests pass,
together with the existing 30 saved-artifact checks and all three arithmetic
resource ledgers. Mathematical priority, published geometric baselines and
the broad multi-resource optimization frontier remain open.
