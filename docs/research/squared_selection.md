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

The computational comparison includes the original seven controls,
all four versioned policies, all refinement history and full-worker checking
and serialization. High-multiplicity near-tie inputs test whether fewer
precision replays pay for the additional product comparisons. The measured
results below distinguish replay savings from the stronger one-pass control.

    python -m unittest discover -s research/spectral_precision -p test_squared_precision.py -v

## Complete-worker experiment

The fixed cohort retains all ten earlier inputs and adds two weighted near-tie
inputs: x=2^1024+1 with 32 copies of each receiver location, and x=2^4096+7
with 128 copies of each. Both have just three geometric sites including the
mandatory anchor. Their tolerances are 1/(64x). Duplicate locations expand
the quota/output contract; they do not create hundreds of distinct geometric sites.

All 396 fresh workers and 132 shared mathematical payloads pass independent
admission, giving 16,071 quota certificates. Of these, 13,203 certify exact
selection, and 306 jobs certify an optimum at every quota. Every policy meets
its stated interval tolerance; the largest width across the cohort is 3/256.
The earlier onefold policies and all four v2 policies each certify all 487
quotas across the twelve unique inputs. Each twofold policy certifies 483.
Direct physical and uniform onefold certify 12 and 14 exact-edge selections,
respectively; their primary contract is total interval accuracy.

The table gives median complete-worker seconds over three repetitions.
Physical, uniform and strict denote the original controls. Cover policies
are the earlier true-cost onefold methods; product policies are v2. Full
means one full-accuracy solve with true-cost checks and eligible matrix reuse.
All raw times, certificates and slower cases remain in the ledger.

| Input | Physical | Uniform | Strict | Half-open | Cover word | Cover 8 | Cover 0 | Product word | Product 8 | Product 0 | Full + reuse |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Irregular 16 sites | 0.099069 | 0.114592 | 0.128790 | 0.118385 | 0.125248 | 0.127926 | 0.222029 | 0.134749 | 0.123462 | 0.231201 | 0.125990 |
| Irregular 32 sites | 0.351070 | 0.357551 | 0.569654 | 0.657829 | 0.744026 | 1.201395 | 2.960616 | 0.841166 | 1.106067 | 2.805287 | 0.747507 |
| Same primitive 32, L=128 | 0.418455 | 0.411579 | 0.665962 | 0.669839 | 0.864797 | 1.268633 | 2.729636 | 0.872960 | 1.178177 | 3.000611 | 0.932727 |
| Same primitive 32, L=1024 | 0.378479 | 0.484148 | 0.689704 | 0.645765 | 0.848979 | 1.177637 | 3.039949 | 0.835844 | 1.368628 | 2.954101 | 0.933315 |
| Same primitive 32, L=4096 | 0.713186 | 0.923220 | 1.038642 | 1.017415 | 1.175533 | 1.640652 | 3.426561 | 1.212594 | 1.682351 | 3.144855 | 1.446647 |
| Scaled irrational square | 0.072394 | 0.073115 | 0.079998 | 0.075998 | 0.075049 | 0.069157 | 0.079185 | 0.068279 | 0.072731 | 0.068803 | 0.078757 |
| Pell x=3363 | 0.072053 | 0.069510 | 0.063506 | 0.073145 | 0.068533 | 0.072247 | 0.070290 | 0.077507 | 0.072982 | 0.079783 | 0.070373 |
| Irrational runners H=16 | 0.103931 | 0.075881 | 0.072455 | 0.065671 | 0.072179 | 0.074945 | 0.067278 | 0.067717 | 0.071785 | 0.066153 | 0.073533 |
| Irrational runners H=128 | 0.076211 | 0.071548 | 0.072932 | 0.069268 | 0.076433 | 0.072684 | 0.076966 | 0.068730 | 0.074239 | 0.072394 | 0.075306 |
| Proportional-root tie | 0.078314 | 0.073006 | 0.079450 | 0.071008 | 0.076860 | 0.083438 | 0.107175 | 0.082247 | 0.075430 | 0.079757 | 0.077657 |
| Integer band H=1024, 64 receivers | 0.114114 | 0.107463 | 0.121939 | 0.120807 | 0.135114 | 0.118975 | 0.135832 | 0.106121 | 0.101185 | 0.104441 | 0.102470 |
| Integer band H=4096, 256 receivers | 0.704787 | 0.745565 | 1.160492 | 1.067368 | 1.003972 | 0.970009 | 1.012946 | 0.702944 | 0.692360 | 0.753325 | 0.683103 |

### Largest near-tie input

For x=2^4096+7, the 256 receivers occupy two locations; the anchor gives
three distinct geometric sites and 257 quota outputs. The following policies
all certify an optimum at every quota. Label counts are cumulative across
attempts, not peak-live-memory measurements.

| Resource | Half-open twofold | Earlier word | Earlier 8 | Product word | Product 8 | Product 0 | Full + reuse |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Complete solves | 14 | 14 | 10 | 1 | 1 | 1 | 1 |
| Fractional decision bits | 4096 | 4096 | 4096 | 0 | 8 | 0 | 4105 |
| DP cost bound, bits | 8194 | 8194 | 8194 | 4098 | 4106 | 4098 | 8203 |
| Retained label records | 14 | 14 | 10 | 1 | 1 | 1 | 1 |
| Matrix root calls | 42 | 42 | 30 | 3 | 3 | 3 | 3 |
| Decision root argument, bits | 16385 | 16385 | 16385 | 8193 | 8209 | 8193 | 16403 |
| Additional selected-output roots | 3 | 3 | 3 | 3 | 3 | 3 | 0 |
| Reused selected-output roots | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| Class-pair tests | 0 | 13 | 9 | 0 | 0 | 0 | 0 |
| Two-root product comparisons | 0 | 0 | 0 | 128 | 128 | 128 | 0 |
| Largest weighted product, bits | 0 | 0 | 0 | 8195 | 8195 | 8195 | 0 |
| Full proof JSON bytes | 3078496 | 3101725 | 3040066 | 2901777 | 2901776 | 2901775 | 2901758 |
| Median executable VmHWM, bytes | 32002048 | 30556160 | 28930048 | 23416832 | 23416832 | 24203264 | 25120768 |

The earlier eight-bit cover is the fastest of the seven earlier policies
that certify every quota on this input. Product-eight has a **28.62 percent
lower median time**, **19.06 percent less sampled VmHWM** and **4.55 percent
fewer proof bytes**: 0.692360 versus 0.970009 seconds, 23,416,832 versus
28,930,048 bytes and 2,901,776 versus 3,040,066 proof bytes. The three raw
times span 0.660084–0.752609 versus 0.865538–1.139382 seconds.

The stronger full-accuracy reuse control is faster still on the median:
0.683103 seconds, with raw range 0.661327–0.761395. It improves the earlier
eight-bit cover by 29.58 percent in median time and 13.17 percent in sampled
VmHWM. This simpler control also uses one solve. Its three high-precision
matrix roots serve both selection and numerical output. Product-eight
instead computes three additional output roots after its low-precision solve.
All methods additionally classify three unshifted squared norms; normalization,
scale tests and independently repeated root computations are separately charged.

Against that matched reuse control, product-eight is **1.36 percent slower
on the median** with overlapping timing ranges, and uses **6.78 percent less
sampled VmHWM**. Its three memory observations lie in 23,384,064–23,420,928
bytes, versus 25,116,672–25,120,768. The proof differs by only 18 bytes;
there is no substantive proof-size advantage between these two new policies.
This is an observed time/memory tradeoff within the tested exact-selection
policy family. It does not establish a statistically resolved latency ranking
or optimality over all algorithms.

Zero-bit initialization is not the fastest new option: its median is
0.753325 seconds, 10.28 percent above the full-accuracy reuse control, despite
its smaller decision words. Across all twelve inputs, product-word and
product-eight are slower than that control on six each; product-zero is
slower on nine. Fewer fractional decision bits or fewer adaptive replays
alone do not minimize complete execution.

The new low-precision decisions use 128 exact product comparisons, with
8,195-bit products and no class-pair tests. Both the producer and checker
form 256 weighted-product values. Output enclosures still involve
16,403-bit arguments, with ordinary output numerators reaching 8,202 bits
and denominators 4,106 bits. Reducing the internal DP bound from 8,203 to
4,106 bits does not reduce the largest integers formed by this numerical-output
stage. This is a statement about the implemented evaluation scheme, not a
lower bound for every way to certify the same output.

### Scaling controls and attribution

At the largest common complex scale in the irregular 32-site cohort,
product-word uses a 60-bit DP bound versus 4,129 bits for the new full-accuracy
control, with identical 4,960 retained labels. Median times are 1.212594
versus 1.446647 seconds, and sampled VmHWM is 22,720,512 versus 33,898,496
bytes: observed reductions of 16.18 and 32.97 percent. Proofs are 517,795
and 517,812 bytes. Their ordinary output still has 4,120-bit numerators
and involves 8,246-bit enclosure arguments.

The earlier cover-word policy is faster on this same input at 1.175533
seconds and has a 517,331-byte proof. Neither word policy performs a
two-root product comparison here. The intrinsic word-allocation benefit
was already present in the earlier study; this rerun supplies no causal
new-comparison improvement on that geometry. The 1,024-bit weighted near-tie
input likewise has a one-pass full-accuracy control with comparable time
and proof size. Both improvements and limitations are retained.

![All policies on the largest weighted near tie](../../research/spectral_precision/results/squared_selection_resources.svg)

## Reproduction, formal verification and limits

The benchmark's 39 Python sources and 13 supporting Lean files were committed
and clean at source revision 59b1d32e8f157733e3cfa8cb5b6567c55eb93240. The
independent admission checks the complete implementation source set, immutable
Git blobs and commit ancestry. Six path/policy API files may evolve through
versioned interfaces, with their original source blobs and complete certificate
semantics retained. Every other implementation source and all formal support
still match current hashes. The earlier v1 experiment keeps its explicitly
pinned historical revision and all original proofs. A timing is attributed to
the original committed implementation; representative current default APIs
replay the saved mathematical payloads byte-identically.

The [new ledger](../../research/spectral_precision/results/squared_selection_resources.json.gz)
has 6,848,934 gzip bytes, SHA-256
c65c5af35c504379c63f7d37d4c69f44126e8a4eec9fca82202e9271a4b8ab3e.
Its 360,590,396 decompressed bytes have SHA-256
adaf36de548feced0ef49a7c6393d660f04a6cd1a56ffb8fbd7980d78cd05fd9.

Every fresh worker includes imports, input generation, normalization,
projection, every solve and screening pass, exact products, numerical output,
independent checking, complete proof serialization and hashing. Wall time
additionally includes process startup and receipt of stdout. Installation,
Lean setup, parent re-admission and archival sharing/compression are outside
the measured worker. Sharing stores a byte-identical mathematical payload
once per configuration; each of its three complete worker objects remains
exactly reconstructable and checked against the original raw byte count and
hash. All workers serialized the entire proof before archival sharing.

VmHWM samples the current executable after proof serialization and before
stdout, including interpreter and shared resident pages. It is not a count
of live labels or unique physical memory. The three repetitions give observed
medians and ranges, not confidence intervals. Fresh processes do not imply
flushed operating-system caches. The study retains all eleven policies,
all twelve inputs and every failed refinement; it measures no energy,
physical-network communication, published-solver superiority or application
speedup. The targeted repeated-location inputs expose a stated resource
contract, rather than representing general industrial workloads.

    python research/spectral_precision/audit_squared_resources.py
    python -m unittest discover -s research/spectral_precision -v

To reproduce the timing experiment, use a clean checkout of the recorded
source revision and run `benchmark_squared.py`. Plot reproduction uses
`plot_squared_resources.py` and the existing optional Matplotlib 3.10.8
requirements. Certificate admission requires only the Python standard library.

The three permanent guarantees were proved at mathematical source revision
eac6cfcf26504aa42417d35e905b12777721c347, using Lean 4.34.1 and mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612. Native `leanchecker` accepts both
new libraries and their two example modules. Exporter
076e8e57707e813375e8f9da8bf989799ace9680 and independent Nanoda
7aa17cf6d5aca6a298db935f5a317076db2d1e25 replay a targeted export of all
three public guarantees: 11,320 logical-dependency declarations checked
without errors, allowing only `propext`, `Classical.choice` and `Quot.sound`.
The export SHA-256 is
a0ecba5409b8c08f23dad18da5fc842e5b1ff279d9c5b62bbd0ae36889e0fbc3.
These are dependency declarations, not 11,320 new mathematical results.
The complete project audit checks 9,296 declarations in 540 modules against
the same three standard axioms.

Those checks establish the scalar and interval theorems. Complete geometric
enumeration and the Python controller remain separately checked executable
evidence. Mathematical priority remains distinct from verification: weighted
root order is classical, and the exact interval formulations have unassessed
priority with low novelty confidence. External filtered-arithmetic/geometric
baselines, a fully integrated direct-physical exact-selection control, and
application data remain needed before broader superiority claims.
