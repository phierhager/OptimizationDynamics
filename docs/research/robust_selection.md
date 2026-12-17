# True-cost onefold covers for planar quota optimization

The [twofold study](selection_precision.md) retains competitors to obtain a
global rounded runner-up lower bound. A different certificate checks the
true cost of every local pruning step. It propagates one path per retained
state/count rather than a pair, and can prove an optimum without proving
uniqueness. Classical dynamic programming, interval arithmetic and common-term
cancellation are the ingredients; mathematical priority of this specialized
all-quota composition remains unassessed.

## Certificate and guarantee

Fix the integer normalized sites, their projection order and p. For each
positive squared length q let w_q=floor(2^p sqrt(q)), and let e_q be zero
when the root is exact and one otherwise. Every directed edge lies between
w_q and w_q+e_q in these units. A path has a literal canonical vertex
sequence, receiver mass, anchor eligibility and an attained rounded cost.

For every incoming path a at a geometric state, the checker requires either
literal retention or a retained path b with no smaller receiver mass,
preserved anchor eligibility and trueCost(b)<=trueCost(a). The cheap test
uses the lower rounded cost of a and the rounded cost plus edge count of b.
When that fails, form the difference of their squared-length multisets.
After cancelling equal terms, write the remaining integer coefficients c_q.
The integer lower bound is

\[
 L=\sum_{c_q\ge0}c_q w_q+
   \sum_{c_q<0}c_q(w_q+e_q).
\]

Then 2^p(trueCost(a)-trueCost(b))>=L. Thus L>=0 certifies domination,
including equality when all terms cancel. This is ordinary signed interval
evaluation; it does not solve unrestricted algebraic comparison.

If the marginal bound is inconclusive, the filter also checks proportional
roots without factoring. A positive integer identity q*r=k² proves
r*sqrt(q)=k*sqrt(r). Terms assigned to the same representative r therefore
have a shared denominator; their integer numerators can cancel exactly.
No approximate equality test is used. The producer tests whether q*r is
a square. The independent checker computes a gcd and verifies two reduced
square identities instead.

The existing dominating-label simulation applies to this true-cost order:
extensions add an identical edge and preserve the relation. The checker
also verifies every retained path's geometric attainment, count, anchor
flag and rounded cost. After local covers succeed, it checks that the
chosen quota witness has no greater true cost than every eligible retained
terminal. Composition therefore certifies an optimal witness for each
successful quota. Distinct equal-cost optima are allowed.

The independent checker imports no producer module. It uses the existing
independent geometry and compact-cost reconstruction, reconstructs all
incoming chains, and evaluates its own signed bounds. The producer uses
the producer's geometry and a separate screening implementation to choose
when to refine. Both computations are part of complete execution.
The reusable Lean dominance theorem supplies the order-theoretic step;
the complete planar enumeration and Python program are not Lean verified.

The permanent formal interfaces are:

| Guarantee | Permanent ID | Assessment |
| --- | --- | --- |
| Signed finite-sum lower bound | ODR-698a349c4f4f543e846b5f10c923c6f8 | Classical; originality not claimed |
| Nonnegative true difference from a signed certificate | ODR-f70b271bfc945ce28214b155597be28b | Classical; originality not claimed |
| Strict finite fractional-part endpoint | ODR-af65f1e42e635d8481c140c5d60b8505 | Classical; originality not claimed |
| First half-open dyadic gap for the two irrational runners | ODR-10f956d6559a5734a48eb9beaf8112f8 | Exact scoped characterization; priority unassessed, confidence low |
| Proportional roots from checked square products | ODR-635afc836530538dab403195059ee7d0 | Classical; originality not claimed |

## Accuracy fallback and limits

The producer begins at zero bits, eight bits, or the existing intrinsic
60-bit DP cost allocation, then doubles precision on failure. It stops
at the same absolute-accuracy cap as the uniform normalized control.
At that cap the original rounded certificate remains valid even if
true-cost domination is unresolved. Selection error, numerical evaluation
and the ordinary dyadic output grid retain their separate budgets.
Every solve, screening pass, root and signature cache remains charged.
The executable retains the previous limits of 64 distinct sites, 4,096
receivers and 16,384 fractional bits; requests beyond them are rejected.

Only an exact-edge witness or independently successful true-cost covers
receive an exact-selection status. A failed cover cannot be promoted by
its coarse cost, a timing result or a matched output on another input.
The local certificate is conservative: a failed pruning comparison can
block exact certification even for quotas that do not need that comparison.

Exact cancellation handles both identical signatures and checked proportional
roots such as sqrt(8)=2sqrt(2). A root class is used only after its integer
identity has been verified. Distinct values can still require substantial
comparison precision; the accuracy fallback remains essential. A general
worst-case algebraic separation bound and resource-optimal exact-stopping
theory are not established here. Root magnitudes, input processing and
numerical output still depend on their complete integer sizes.

With M encountered positive radicands, each new radicand tests at most the
previous representatives. Thus a screening attempt uses at most M(M-1)/2
class-pair tests, one extra producer root and two independent-checker roots
per pair, plus the checker's gcd. For maximal squared norm N, product-root
arguments have at most twice N's bit length, and signed class numerators
have magnitude at most 2mN. Caches currently restart on refinement;
all repeated work and its precision bounds remain charged.

The half-open twofold control uses the stronger C_1+I_1<=C_2 test when
I_1>0. Its first true cost is strictly below C_1+I_1. This bypasses the
Pell closed-endpoint obstruction and prevents attributing that elementary
boundary improvement to onefold propagation. The stricter earlier policy
and all its historical measurements remain unchanged.

## Falsifiable tests and comparison

Independent exhaustive subsets check rational clouds, duplicates and
collinear inputs. Other tests retain failed local comparisons at p=8,
successful p=12 covers on the unscaled 32-site fixture, exact square ties
by cancellation, Pell selection at zero bits, inaccurate exactness claims
at the fallback cap, proportional-root certificates and forged paths/counters.
These feasibility checks are separate from the measurements below.

A proportional-root control uses receivers (1,1), (3,-1), (2,-2), three
copies of (3,3), and (101,0), with mandatory anchor zero. At quota three,
avoiding the last two locations forces the rectangle with perimeter
2sqrt(2)+2sqrt(8)=6sqrt(2). Any hull containing (3,3) has perimeter at
least 2sqrt(18)=6sqrt(2), attained by its segment. Any hull containing
(101,0) costs at least 202 in full-perimeter units. Thus both displayed
hulls are optimal. The content is one because the anchored squared norms
2 and 10201 are coprime; a common Gaussian factor cannot remove this tie.
Identical-signature cancellation alone certifies only seven of eight
quotas at the accuracy cap. Checked proportionality resolves the missing
quota. The original filter and its limitation remain in Git history;
the test checks both the marginal-bound failure and the stronger certificate.

A stronger near-tie control has anchor zero and sites (x,1),(x,2), x=2^H.
For p<H their two floor roots are both x*2^p, so even half-open independent
edge intervals overlap. At p=H their floor roots become x² and x²+1.
The first half-open endpoint gap therefore occurs at H bits. The triangle
is included in the executable quota check. This is a limitation of the
independent root-interval certificate: squared-norm comparison orders
the singleton distances immediately. No unrestricted precision lower
bound is asserted.

## Complete-worker experiment

The fixed cohort contains the seven inputs of the earlier twofold study,
the H=16 and H=128 irrational-runner controls, and the proportional-root
tie above. All seven policies use the same geometry, compact paths and
numerical-output contract. Three fresh workers per configuration give
210 jobs, 70 shared mathematical proof payloads and 3,465 quota certificates.
The independent admission checks every payload and all three raw receipts.
All intervals have width at most epsilon; the largest is 3/256. There are
2,517 exact-selection quota certificates, and 132 jobs certify an optimum
at every quota.

The following are median complete-worker seconds. Direct means the physical
matrix-reuse control; uniform is normalized onefold absolute precision;
strict and half-open are the twofold controls. Word, eight and zero are
the true-cost onefold policies. The ledger retains all three raw times,
including every slower configuration.

| Input | Direct | Uniform | Strict | Half-open | Word | Eight | Zero |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Irregular 16 sites | 0.100060 | 0.104655 | 0.142877 | 0.118501 | 0.132651 | 0.115621 | 0.234670 |
| Irregular 32 sites | 0.438432 | 0.417596 | 0.692046 | 0.680274 | 0.909479 | 1.349554 | 2.977450 |
| Same primitive 32, L=128 | 0.408500 | 0.576679 | 0.754716 | 0.673578 | 0.991833 | 1.384622 | 3.043861 |
| Same primitive 32, L=1024 | 0.425709 | 0.467060 | 0.884488 | 0.667484 | 0.848095 | 1.352808 | 3.371915 |
| Same primitive 32, L=4096 | 0.684119 | 1.040963 | 1.086936 | 1.077230 | 1.306596 | 1.737245 | 3.489643 |
| Scaled irrational square | 0.076397 | 0.076574 | 0.088423 | 0.077519 | 0.083225 | 0.080629 | 0.081778 |
| Pell x=3363 | 0.076706 | 0.066329 | 0.078916 | 0.070516 | 0.077438 | 0.081443 | 0.081810 |
| Irrational runners H=16 | 0.068898 | 0.077652 | 0.085656 | 0.078394 | 0.092539 | 0.073509 | 0.087193 |
| Irrational runners H=128 | 0.087098 | 0.074301 | 0.071982 | 0.080514 | 0.074462 | 0.080010 | 0.094927 |
| Proportional-root tie | 0.083923 | 0.079381 | 0.082113 | 0.080575 | 0.074655 | 0.089963 | 0.078559 |

Each true-cost policy certifies all 165 quotas across the ten unique inputs.
Both twofold policies certify 161: 31/32 on the unscaled irregular cloud,
3/4 on the square, and 6/8 on the proportional-root control. The direct
and uniform controls certify 10 and 12 exact selections, respectively;
their primary contract is interval accuracy. Thus the extra exactness
on these tied and locally ambiguous cases is independently checked,
not inferred from agreement between algorithms.

### Largest-input resource tradeoff

For L=4096, all exact-selection policies select the same optimal quota
witnesses. The complete execution includes the additional onefold screening
pass and the independent replay. Retained labels are counts across every
attempt, rather than a peak-live-memory estimate.

| Resource | Direct | Uniform | Strict | Half-open | Word | Eight | Zero |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Complete solves | 1 | 1 | 1 | 1 | 1 | 2 | 6 |
| Final fractional edge bits | 11 | 4110 | 41 | 41 | 41 | 16 | 16 |
| DP cost bound, bits | 4127 | 4129 | 60 | 60 | 60 | 35 | 35 |
| Retained label records | 4960 | 4960 | 9020 | 9020 | 4960 | 9920 | 29760 |
| Transition relaxations | 35960 | 35960 | 63365 | 63365 | 35960 | 71920 | 215760 |
| True-cost screen comparisons | 0 | 0 | 0 | 0 | 87328 | 123753 | 269453 |
| Class-pair tests | 0 | 0 | 0 | 0 | 0 | 45 | 4807 |
| Full proof JSON bytes | 517718 | 592476 | 664057 | 664893 | 517331 | 707596 | 1468739 |
| Median executable VmHWM, bytes | 30289920 | 30539776 | 25559040 | 25567232 | 22683648 | 25436160 | 37875712 |
| Exact-selection quotas / 32 | 1 | 1 | 32 | 32 | 32 | 32 | 32 |

Compared with half-open twofold propagation, word-budget onefold uses
**22.19 percent fewer proof bytes** and **11.28 percent less sampled
VmHWM**, with 4,960 versus 9,020 retained labels. Its median complete time
is **21.29 percent greater**: 1.306596 versus 1.077230 seconds. All three
times span 1.281543–1.351837 versus 0.998751–1.109747 seconds. Relative to
the strict twofold control, the proof and memory reductions are 22.10 and
11.25 percent, with a 20.21 percent time increase. This supplies a smaller
proof and memory point at additional computational cost on the measured
internal exact-selection frontier.

The direct accuracy control is faster at 0.684119 seconds, with raw range
0.658802–0.877728. Onefold screening is slower than the half-open control
on eight of ten inputs. Zero-bit initialization is slower than the same
half-open control on nine of ten, and the eight-bit policy on seven.
Smaller initial words alone do not minimize complete execution.

For all three scaled irregular inputs the word policy's sole p=41 decision
certificate is byte-identical, as checked independently. The signed-sum
bound is 61 bits. Its screening needs no class-pair tests on these inputs.
Eight-bit and zero-bit refinement instead repeat the geometry and compare
radical classes. At L=4096 the latter uses 4,807 additional producer roots,
9,614 checker roots and 4,807 checker gcds across its attempts. Each solve
also needs its 496 cached matrix roots; selected numerical evaluation
uses 61 additional roots. Classification, normalization, replay and all
repeated work are separately recorded, not hidden in a single root count.

The square certifies all selections in one p=0 solve by common-term
cancellation. The proportional-root tie uses two class-pair tests under
word initialization, charging two producer roots, four checker roots and
two checker gcds. Both use exact identities. Conversely H=128 requires
nine word-initialized onefold solves through p=128; its DP bound exceeds
256 bits. The nominal 60-bit initialization does not impose a universal
precision cap or remove intrinsic near ties.

Every largest input still has 4,111-bit coordinates. Selected numerical
roots reach 8,246-bit arguments and ordinary output numerators 4,120 bits;
denominators use at most nine bits. The computation and memory measurements
do not establish lower energy or physical communication. Three shared-host
repetitions give observed medians and ranges, not confidence intervals.
Published geometric and filtered-arithmetic baselines, independent workloads
and applications remain needed before a state-of-the-art claim.

![Complete worker times and full proof sizes](../../research/spectral_precision/results/robust_selection_resources.svg)

## Reproduction and formal evidence

The 37 Python sources and 11 supporting Lean files were committed and clean
at source revision 9c61d6237569d7a2c9e814b05dc0286df0ce0252 before timing.
Admission checks immutable Git blobs and ancestry for the complete source
closure. Frozen dependencies also match current files. The four policy
modules can evolve through versioned interfaces; for this specific source
revision their historical hashes are checked against Git, and the current
independent checker must still admit every original v1 proof. Regression
tests also reproduce representative v1 producer payloads byte for byte.
These historical timings refer to the committed implementation above.
The [ledger](../../research/spectral_precision/results/robust_selection_resources.json.gz)
has 3,803,965 gzip bytes, SHA-256
5b0c9559dda1762a52bc4751e1195b06dd506b46109bed432efd6f181c6c158f.
Its 186,882,724 decompressed bytes have SHA-256
676fc48541f881acf1220c7ecbafba7bcb91226de95ad72239da257d90879e67.

Every worker includes imports, generation, normalization, all solves and
screening passes, numerical output, independent checking, full proof
serialization and hashing. Wall time additionally includes process startup
and receipt of stdout. Installation, Lean setup, parent re-admission and
aggregate archival compression are excluded. VmHWM is sampled from the
current executable after serialization and before stdout; it includes the
interpreter and shared resident pages. It is neither peak-live labels nor
unique physical memory.

The archive stores each byte-identical mathematical payload once per
configuration, alongside all three worker receipts. Combining the payload
with a receipt reconstructs the exact full worker JSON, including its
original output-byte count and hash. Every worker serialized the entire
proof before this archival sharing. The reported proof sizes and timing
gain no credit from deduplication outside the worker clock.

    python research/spectral_precision/audit_robust_resources.py
    python -m unittest discover -s research/spectral_precision -v

`benchmark_robust.py` deliberately regenerates the full experiment from
a separate checkout of its recorded source revision; the v1 study auditor
requires that revision. This avoids attributing later policy extensions or
new import dependencies to the historical timings.
`plot_robust_resources.py` uses the optional pinned
Matplotlib 3.10.8; certificate admission requires only the standard library.

Lean 4.34.1 and mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 check
the four new subject modules and their examples. Native `leanchecker`
accepts all eight modules. Exporter
076e8e57707e813375e8f9da8bf989799ace9680 and independent Nanoda
7aa17cf6d5aca6a298db935f5a317076db2d1e25 replay the first four guarantees'
combined closure, checking 207,378 declarations, and the targeted
proportional-root theorem's closure, checking 11,145 declarations, without
errors. These overlapping counts are not unique project theorem counts.
The broad example export permits imported metaprogramming's
`Lean.trustCompiler` and skips unused `sorryAx` and reduction axioms;
the targeted proportional-root replay permits only `propext`,
`Classical.choice` and `Quot.sound`. The complete project axiom audit also
permits only those three standard axioms. These checks establish the stated
formal lemmas, independently of the executable-certificate evidence for
planar enumeration. They do not settle mathematical priority or verify
the complete Python program in Lean.

    python -m unittest discover -s research/spectral_precision -p 'test_robust_precision.py' -v
