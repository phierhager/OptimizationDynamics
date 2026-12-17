# Selection precision and numerical output precision

The exact common-radical route removes irrational objective comparisons. This
study addresses general rational planar inputs whose normalized edge lengths
remain irrational. Gaussian normalization supplies exact integer geometry;
all policies use the same normalized frame and independent projection order.
The algorithmic question is how often high numerical precision must enter
the path dynamic program, rather than just the final output.

## Distinct twofold covers

For a set R of represented paths, a twofold cover retains a path literally
or supplies two distinct paths in R with the same geometric state, no less
receiver mass, preserved anchor eligibility and no greater rounded cost.
Every retained label must be an actual strict convex chain. Distinctness
concerns canonical hull paths, not two copies of a label or a scalar cost.

`Complexity/Certificates/TwoCover` proves composition, preservation under an
injective common extension, and transfer of a runner-up lower bound. If a
candidate differs from a fixed incumbent, at least one of its two distinct
dominators differs from that incumbent too. Ordinary one-cover dominance
does not suffice. The executable checker validates attainment and every
initial/transition cover independently. Geometry and full program correctness
remain outside the generic Lean theorem.

This is classical multiplicity-preserving simulation and k-best dynamic
programming. Interval gap tests and adaptive arithmetic are established
ideas. Mathematical priority of their specialized all-quota resource
composition has not been determined; no new general k-shortest-path or
filtered-predicate theorem is claimed.

## A decision certificate

After normalization let integer q_e be the squared edge lengths and c the
common squared-distance content. Physical lengths are sqrt(c q_e)/S. At
scale 2^p the coarse weight is floor(2^p sqrt(q_e)). Let C_1 and C_2 be the
two least rounded perimeters of distinct admissible hulls for a quota, and
let I_1 count nonexact directed edges of the first hull. Then

\[
 C_1+I_1<C_2
\]

certifies that the first hull is the unique true optimum. A sole feasible
hull is also exact; I_1=0 certifies an optimum without uniqueness. These
certificates are invariant under multiplication of the original offsets
by a common nonzero Gaussian integer. The expensive output roots are then
computed only for edges occurring in the selected quota witnesses.

For a fixed finite instance with unique normalized perimeters and minimum
positive gap gamma, the conservative condition 2m*2^-p<gamma suffices for
every quota's strict separation. Coarse edge error per hull is less than
m*2^-p. Thus sufficiently fine rounding identifies the true winner and puts
its upper endpoint below every competitor's lower endpoint. The decision
precision bound depends on this intrinsic gap and geometry, independently
of a common complex scale. Large input, preprocessing and numerical output
bits remain necessary. This is a written resource argument, not a new
unrestricted optimization lower bound.

If separation fails, refinement stops at a budget guaranteeing the requested
absolute accuracy. For a selected hull with I nonexact edges, its physical
excess is at most I*ceil(sqrt(c))/(2S*2^p). Subtract this quantity from the
selected hull's independently evaluated lower endpoint; its upper endpoint
bounds the optimum from above. Selection error and root evaluation each
receive one quarter of the interval budget. The remaining half permits
directed rounding onto the final ordinary dyadic output grid. This reuses
the established directed-rounding certificate calculus and avoids expanded
output denominators from conservative slack subtraction. Every attempted
solve and every large intermediate remain charged.

## Exact near-tie obstruction

For any integers x>=2 and t>=1, the Lean theorem
`Precision.RunnerIsolation.ceil_sqrt_strict_gap_iff` proves

\[
 \lfloor t\sqrt{x^2-1}\rfloor+1<tx
 \quad\Longleftrightarrow\quad t\ge2x.
\]

A Pell solution x²-2y²=1 realizes these competing distances with anchor zero
and sites (y,y),(x,0). The normalized content is one. On their singleton
quota, the directed gap test needs exactly the smallest p with 2^p>=2x.
Decision precision therefore cannot have a universal constant bound even
with only two receivers. This is a sharp threshold for this certificate;
other exact comparisons can use the algebraic inequality x²-1<x² directly.
The singleton price gap is
gamma_x=1/(x+sqrt(x²-1)), between 1/(2x) and 1/x. The exact threshold
therefore matches the sufficient logarithmic dependence on inverse gap,
up to additive constants for fixed vertex count, within this directed
strict closed-endpoint protocol. This matching order does not lower-bound symbolic
algebraic comparison.

There is a stronger interval control as well. When I_1>0, the first true
normalized perimeter is strictly below C_1+I_1, because each counted
nonexact edge has fractional part strictly below one. Consequently
C_1+I_1<=C_2 already proves a unique optimum. On the Pell singleton,
even p=0 has C_1=2x-2, I_1=2 and C_2=2x. Its nonexact upper endpoint
equals the competitor's exact lower endpoint, which suffices for strict
true ordering. No growing precision or symbolic radical elimination is
needed for this stronger certificate.

Thus the Lean threshold describes separation of closed numerical endpoints,
not an intrinsic near-tie obstruction. The saved version-one policies use
the stricter test and deliberately retain their measured refinement
history. The regression tests preserve this counterexample to a broader
precision interpretation. Half-open endpoints, cancellation and robust
onefold covers are stronger controls for subsequent algorithm comparisons.

Equal irrational-cost optima give a separate obstruction: retaining two
best distinct hulls does not identify an entire exact cost class. Such
quotas may require the accuracy fallback even after a large common scaling.
No gap guarantee is asserted in the presence of a zero optimality gap.

## Controlled experiment

The fixed comparison includes a direct physical-edge control: compute all
rounded physical edges once, run the same one-best geometry, and reuse the
matrix for output. It needs one root-error budget and the final output-grid
guard, without a separate numerical evaluation phase. This avoids assigning
an advantage to redundant output-root work in a weaker baseline. Normalized
one-best and two-best uniform controls
and two adaptive two-best policies are compared separately. One starts with
eight fractional decision bits and doubles on failure. The other spends
the remaining capacity of a fixed 60-bit DP cost-word budget, computed from
the intrinsic maximum edge length and vertex count, then doubles on failure.
The budget is independent of a common complex scale. It is an initial
arithmetic allocation rule, not a universal cap when intrinsic geometry or
small gaps need more bits. Both policies stop at the absolute-accuracy
fallback budget.

The cohort contains two irregular integer polygons, three coprime complex
scalings of the larger polygon, an irrational tie control and a Pell near-tie
control. Inputs, policies, source hashes and repeated complete-worker jobs
were fixed before timing. Runtime, proof bytes, all attempted solves,
DP cost-word bounds and final root/output sizes are separate resources.
All policies use a compact path-certificate format: scalar edge weights and
path costs are reconstructed by the independent checker instead of being
serialized redundantly. Prefix-cost caches avoid repeated sum evaluation.
Reconstruction and all high-precision square roots remain part of complete
verification time. Proof-size changes must therefore be assessed after this
stronger encoding control.
Equal squared lengths share a cached root, including reverse edges. The
same reconstruction rule applies to selected output roots, so numerical
root witnesses receive the same compact treatment as DP edge weights.

The permanent proof identities are `ODR-a1a7afec96575ceeaf59f27ecb91c482`
for runner-up lower bounds and `ODR-a9fc2606ba6654a4a6bc63142b33c0de` for
the exact integer-root threshold. Their mathematical sources are committed
at `2bdba0b2f07ac568e51f7079a2da6fd39da24dbc`. The generic covers are recorded
as classical formalizations. The specialized threshold's mathematical
priority remains unresolved; its arithmetic ingredients are classical.

## Measurements and resource limits

The [saved ledger](../../research/spectral_precision/results/selection_precision_resources.json.gz)
contains seven inputs, five policies and three cyclically ordered fresh-worker
repetitions: **105 jobs and 2,265 quota certificates**. Independent admission
reconstructs every edge weight and path cost, checks every initial and
transition cover, and verifies attainment, runner-up separation, final root
bounds and the output grid. All policies satisfy their requested absolute
interval width. There are 1,389 exact-selection quota certificates and
45 jobs exact on every quota. A certified optimum can be nonunique when
all selected normalized edges are exact.

All but the Pell control request epsilon=1/64. The latter requests
epsilon=1/215232. The labels 16 and 32 count all sites including the mandatory
anchor; their receiver counts are 15 and 31. Multipliers are
g_L=(2^L+1)+i(3*2^L-1); their two components are coprime. Every cohort input
fails the earlier exact common-radical recognizer. Thus these are general
irrational-edge tests, rather than repeated accepted examples.

Complete-worker wall seconds, median of three:

| Input | Direct physical | Uniform one | Uniform two | Adaptive from 8 | Word budget |
| --- | ---: | ---: | ---: | ---: | ---: |
| Irregular 16 | 0.103100 | 0.131300 | 0.128318 | 0.152474 | 0.124812 |
| Irregular 32 | 0.493456 | 0.497433 | 0.757907 | 1.383851 | 0.714107 |
| Irregular 32, L=128 | 0.481316 | 0.520498 | 0.763926 | 1.328413 | 0.739439 |
| Irregular 32, L=1024 | 0.479574 | 0.443835 | 0.861276 | 1.292831 | 0.797265 |
| Irregular 32, L=4096 | 0.785473 | 1.147992 | 1.704765 | 1.837302 | 1.171175 |
| Square ties, L=128 | 0.106078 | 0.074838 | 0.086233 | 0.085019 | 0.078113 |
| Pell x=3363 | 0.073488 | 0.076313 | 0.078359 | 0.083947 | 0.078392 |

![Decision-word bounds and complete-job timings on the fixed primitive geometry](../../research/spectral_precision/results/selection_precision_resources.svg)

The figure retains the minimum and maximum of all three jobs. These are
observations on a shared host, without confidence intervals. Direct and
uniform one promise accuracy and attained policies; the twofold policies
can additionally certify exact optimal selections. Comparisons below
state that difference explicitly.

At L=4096:

| Resource | Direct physical | Uniform one | Uniform two | Adaptive from 8 | Word budget |
| --- | ---: | ---: | ---: | ---: | ---: |
| Conservative DP cost bound, bits | 4127 | 4129 | 4129 | 35 | 60 |
| Fractional decision bits | 11 | 4110 | 4110 | 16 | 41 |
| Attempted solves | 1 | 1 | 1 | 2 | 1 |
| Retained labels across attempts | 4960 | 4960 | 9020 | 18040 | 9020 |
| Transition relaxations | 35960 | 35960 | 63365 | 126730 | 63365 |
| Decision matrix roots | 496 | 496 | 496 | 992 | 496 |
| Largest decision root argument, bits | 8244 | 8247 | 8247 | 59 | 109 |
| Additional selected-edge roots | 0 | 61 | 61 | 61 | 61 |
| Exact-selection quotas out of 32 | 1 | 1 | 32 | 32 | 32 |
| Proof JSON bytes | 517718 | 592476 | 664070 | 1001954 | 664057 |
| Median executable VmHWM, bytes | 30068736 | 30175232 | 40337408 | 30486528 | 25333760 |

Root counts cache equal positive squared lengths, including reversed edges.
The independent checker reconstructs the same 496, 496, 496, 992 and 496
matrix roots, respectively; it also reconstructs the extra 61 selected
roots where applicable. Normalized policies additionally classify 496
primitive squared lengths and compute one scale root. All methods include
Gaussian normalization and its complete input/content checks. These are
separate counters, rather than a claim that the tabulated matrix roots
are the entire arithmetic workload.

The word-budget policy certifies the same selected hulls as uniform two
with the same 9,020 labels and 63,365 relaxations. Its observed median is
**31.30 percent lower**, and its sampled VmHWM is **37.20 percent lower**.
All three wall times are 1.128381–1.533153 seconds versus
1.575091–1.935845 seconds. This is an internal exact-selection-certificate
comparison on this input. The direct accuracy-only control takes
0.754403–0.957579 seconds and remains faster. There is no demonstrated
overall accuracy-only runtime improvement over that stronger control.

The compact representation makes uniform two and word-budget proofs nearly
equal in size: only 13 bytes differ. Smaller decision words do not by
themselves compress retained paths or numerical output. The eight-bit
initialization reaches even smaller words but performs two solves, has a
larger proof, and is slower than uniform two on six of seven cohort inputs.
Its lower decision precision alone is therefore insufficient to improve
complete runtime.

For the three scaled irregular inputs, the adaptive attempts are exactly
the same at p=8 and p=16, and the word-budget attempt is exactly the same
at p=41. All 32 quota selections are certified exact. On the unscaled
32-site input, the absolute-accuracy cap stops refinement at p=12 and
only 31 quotas receive exact-selection certificates. This illustrates
that the fixed-p invariance theorem does not remove the controller's
separate accuracy cap.

The square's quota-two optimum is tied and irrational. The eight-bit
policy attempts p=8,16,32,64,128,140; the word policy attempts p=56,112,140.
Both fall back at the accuracy budget. The Pell input refines p=8 to p=16.
The exact singleton isolation threshold is p=13 since 2^12<6726<=2^13;
doubling deliberately overshoots it. The Lean threshold theorem and
independent subset checks distinguish a necessary certificate precision
from this particular schedule's allocation.

No global peak-precision reduction is established. Every largest input has
4,111-bit coordinates. Numerical root arguments still reach 8,244 or
8,246 bits, and output numerators reach 4,120 bits. Ordinary output
denominators use at most nine bits on the equal-tolerance inputs.
Normalization, recognition and numerical output remain in every measured
worker. The study measures no energy, physical communication, application
speedup or state-of-the-art solver advantage.

## Reproduction and mathematical verification

The benchmark's 31 Python sources and six supporting Lean files are bound
to source commit 45e0b58699dc53ce93740abf5a55641820cc1231. Admission checks
immutable Git blobs and commit ancestry. The two path API modules may evolve
through versioned interfaces; their original blobs remain mandatory and
representative complete payloads replay byte-identically. Every other source
and all formal support still match their current hashes. The ledger
is 7,600,081 gzip bytes with SHA-256
fbb9ac754410127caa2c7c843c18860f57e7c98377e3e739af12662ff7cd157c.
Its 391,006,343 decompressed bytes have SHA-256
57e56901e329df7502089651af5c9502643d1ca15cfe1a7de7eee6a5c81ca942.
Every raw run, certificate, audit and proof digest is retained. Parent
re-admission, aggregate compression and installation are outside the worker
clock; imports, construction, independent checking and serialization are
inside it. VmHWM samples the current executable after serialization and
before stdout, and includes interpreter and shared resident pages.

    python -m unittest discover -s research/spectral_precision -v
    python research/spectral_precision/audit_selection_resources.py

After committing the source closure, benchmark_selection.py deliberately
regenerates the complete experiment. Plot reproduction uses
plot_selection_resources.py and the optional pinned Matplotlib 3.10.8
requirements. Certificate verification needs only the Python standard library.

Lean 4.34.1 with mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
checks both new subject modules and their examples. The project axiom audit
permits only propext, Classical.choice and Quot.sound. Native leanchecker
independently accepts both example modules. Exporting their combined
dependency closure with lean4export
076e8e57707e813375e8f9da8bf989799ace9680 and replaying it with Nanoda
7aa17cf6d5aca6a298db935f5a317076db2d1e25 checks 189,326 declarations.
Unused imported sorryAx and reduction axioms are excluded from that replay;
imported metaprogramming uses Lean.trustCompiler, which is absent from
the new project theorem dependencies. These checks establish the stated
formal lemmas. They do not formalize the complete Python geometry or settle
mathematical originality.
