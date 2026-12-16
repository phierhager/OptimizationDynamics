# Finite rational output and a communication–computation tradeoff

Cycle 3, 16 December 2026. This completes the output-rounding analysis for a
specific rational representation of the [ordered spectral prox](ordered_prox.md).
The earlier certificate only bounded ideal sigmoid outputs. The new decoder
returns **exact rational cumulative probabilities**. Converting them again to
floating point would require a further rounding analysis.

This is a locally derived composition of established entropy inequalities,
square-root/Fisher companding, isotonic pooling, and discrete resource
allocation. Its mathematical priority is not established. The constant below
is conservative, and the codec is a research implementation.

## A margin-free finite-output bound

Let `v=σ(r)` be the exact optimum in an original isotonic block, put
`w=σ(r/2)`, and define

\[
 \phi(u)=\frac{u^2}{u^2+(1-u)^2},\qquad \phi(w)=v.
\]

For `M=2^b`, choose an integer `0≤j≤M`, set `u=j/M`, and certify
`|u-w|≤9/(16M)`. The slack permits a finite interval calculation even at an
exact rounding tie. The selected probability `φ(u)` is rational, including
the possible values zero and one.

**Proposition.** With natural logarithms,

\[
 \mathrm{KL}(\mathrm{Ber}(\phi(u))\Vert\mathrm{Ber}(v))
 \le16 M^{-2}.
\]

**Proof.** The classical inequality `KL≤χ²` follows term by term from
`log x≤x-1`, including selected zero masses by continuity. Set
`D=u²+(1-u)²≥1/2`, `T=w(1-w)>0`, and `N=u+w-2uw≥0`. Direct algebra gives

\[
 \chi^2(\phi(u),\phi(w))=
 \frac{(u-w)^2 N^2}{D^2 T^2}.
\]

If the index is interior, `u≥1/M` and `1-u≥1/M`. The rounding radius implies
`w,1-w≥7/(16M)` and `|u-w|≤(9/7)min(w,1-w)`. Since
`N=2T+(u-w)(1-2w)`, considering the two sides of `w=1/2` gives
`N≤(23/7)T`. At `u=0`, the radius gives `w≤9/16`, hence
`N/T=1/(1-w)≤16/7`; the other endpoint is symmetric. Thus in every case

\[
 \chi^2\le
 4\,(9/16)^2(23/7)^2M^{-2}<16M^{-2}.
\]

Lean checks this complete scalar argument, the half-logit identity, and the
classical finite-distribution `KL≤χ²` inequality in
`Geometry/Simplex/BernoulliQuantization.lean`. It reuses the library's existing
`relativeEntropy`; it does not introduce another general KL definition.

## Repair without a transcendental decoder

Mixed choices of `b_B` can invert the probabilities of neighboring original
blocks. Let `U_B=φ(j_B/2^b_B)`. Apply ordinary weighted PAVA to **probabilities**,
with weights `D_B`, returning ordered rational values `V_B`. This differs from
the previous Euclidean repair in logit coordinates.

**Contraction.** If `r_B` are the ordered true logits, then

\[
 \sum_BD_B\mathrm{KL}(\mathrm{Ber}(V_B)\Vert\mathrm{Ber}(\sigma(r_B)))
 \le\sum_BD_B\mathrm{KL}(\mathrm{Ber}(U_B)\Vert\mathrm{Ber}(\sigma(r_B))).
\]

**Proof.** On each constant repaired run, its value is the exact weighted
mean of the input probabilities. Jensen decreases the weighted sum of
`f(p)=p log p+(1-p)log(1-p)`, including endpoints. The PAVA prefix conditions
are `Σ_prefix D(U-V)≥0` with total zero. Summation by parts against the
nondecreasing `r` gives `ΣD r(U-V)≤0`. Therefore the linear term in
`f(p)-r p+log(1+exp r)` also decreases. This is a specialization of the
established isotonic/Bregman principle, not a claim of a new projection theorem.

The repaired values remain constant on every **original** spectral block,
so the earlier structural residuals still cancel. The actual variational
objective gap is exactly the weighted KL sum above. Consequently

\[
 \boxed{\operatorname{Gap}(V)\le16\sum_B D_B4^{-b_B}.}
\]

At fixed span `S=ΣD_B`, uniform precision has bound `16 S 4^-b`, independent
of the number of sites and with no minimum-probability or bounded-score
assumption. The complete grid error is included. This is a precision frontier
for this prox, not an unrestricted optimization oracle bound.

`Complexity/Precision/RationalOrderedProx.lean` checks the weighted composition
under an **explicit divergence-contraction hypothesis**. The PAVA/Jensen
argument and the full spectral identification have written proofs; they are
not yet complete Lean developments. The independent instance verifier checks
the actual repaired means and all prefix conditions, without running PAVA.

### A standard covering lower bound

For one block of weight `S`, any fixed codebook of `N` probabilities achieving
`S KL(U(v) || v)≤ε` for every `v∈[1/4,3/4]` needs

\[
 N\ge \frac1{2\sqrt{2\varepsilon/S}}.
\]

Pinsker's inequality bounds every covered interval's length by
`2 sqrt(ε/(2S))`; the intervals must cover length `1/2`. Thus fixed-length
messages require at least `0.5 log₂(S/ε)-1.5` bits. Our `M+1`-symbol grid
uses `0.5 log₂(S/ε)+O(1)` bits, matching that exponent. The same covering
obstruction holds for rational logits by density. This is a classical
covering argument, written here but not Lean formalized; it is not a new
information-theoretic lower bound or a multi-block wire-optimality theorem.

For comparison, ordinary nearest dyadic rounding of `v` itself has a
worst-case gap of order `S 2^-b`: at `v=2^-b/4`, it selects zero and
`-S log(1-v)≥S2^-b/4`. The nonuniform grid avoids this boundary loss. Its
exact rational numerators and denominators can require more bits than the
transmitted index; these are separate representation costs.

## Exact enclosure witnesses

The encoder encloses `w=σ(r/2)` using only rational arithmetic. For positive
`a≤1/2`, truncating the exponential series after order `N` gives

\[
 L_N=\sum_{k=0}^N a^k/k!,\qquad
 L_N\le e^a\le L_N+
 \frac{a^{N+1}/(N+1)!}{1-a/(N+2)}.
\]

Range reduction and repeated squaring enclose `e^|r/2|`; the sign determines
the corresponding sigmoid interval. An interval of width at most
`1/(64M)` suffices: round its midpoint to a grid index, then check both
endpoint distances against `9/(16M)`. This avoids deciding exact ties.
For saturated scores, `|r/2|≥k` implies the appropriate sigmoid tail is at
most `2^-k`, using `e≥2`. Taking `k=b+6` bounds witness size even for enormous
scores. Zero scores have an exact half witness.

The research certificate records the Taylor order or the tail exponent.
The verifier independently reconstructs the enclosure using direct powers
and factorials, rather than the encoder's term recurrence. These Taylor/tail
theorems have written justifications and numerical cross-checks, not an
executable Lean verification of the Python interval routine. The implementation
rejects error exponents beyond 256, index precision beyond 1,024, or Taylor
orders beyond 256; no unsupported output is silently accepted.

## Deterministic planning and complete packets

The model has shared exact ordered sites. Source scores are available at the
encoder; the decoder receives an approximate prox distribution, not the source
input or a proof of its correctness. A separate certificate contains the source
input for research verification. Sending that certificate, establishing the
shared sites, and application transport framing are additional costs.

For the envelope `Σ16D_B4^-b_B≤ε`, classical discrete-convex allocation
minimizes `Σb_B`. A simple per-bit heap costs work proportional to the total
bit budget. The implementation uses a faster, equivalent water-filling rule:

1. Choose the smallest `b_B≥0` with `16D_B4^-b_B≤ε/B`. Integer bit lengths
   and a constant number of exact power comparisons find these levels.
2. Maintain the smallest selected last-bit penalty `3e_B`, where
   `e_B=16D_B4^-b_B`. Remove that bit while the error remains at most `ε`.
   Remove larger indices first on equal penalties, reversing the canonical
   greedy tie order.

Every initially selected marginal is strictly larger than every unselected
one. The initial allocation is therefore a prefix of the canonical greedy
ordering. Removing its smallest last marginal reverses that ordering, so
the stopping point is the same minimum-budget allocation. Every removal
costs more than `3ε/(4B)`, hence fewer than `4B/3` removals occur. There are
`O(B log B)` heap/comparison operations, plus rational and integer bit costs;
this does not mean unit-cost bit complexity. Water filling itself is classical.

The verifier uses the final marginal threshold `τ`, not either planner. It
checks `max next_gain≤τ`, `E+τ>ε`, and the selected/unselected **index tie
order**. The latter matters: two optimal precision arrays can parse the same
packet into different bit fields. Optimality alone would not prove that the
regenerated decoder plan matches the certificate.

The `ODP1` format charges all of these fields:

| Field | Size |
| --- | ---: |
| Magic/version, site count, pool count, flags, error exponent | 15 bytes |
| Digest of canonical shared rational sites | 32 bytes |
| Original pool partition | Shorter of cut bitmap and endpoint list |
| Each grid index, including its endpoint symbol | `b_B+1` bits |
| Zero padding | 0–7 bits |
| Payload checksum | 32 bytes |

No sign or unbounded integer-logit field is needed. The precision array is
regenerated from the shared geometry, transmitted partition, and accuracy
exponent. Its communication cost is replaced by **charged computation**, not
discarded. Both mixed and uniform baselines use the same format and side
information. The 79 fixed bytes count even when the problem is tiny.
Checksums detect inconsistent data; cryptographic authentication is outside
this numerical guarantee.

## Reproducible measurements and limits

The same eight inputs from cycle 2 are tested at objective target `2^-24`.
Both modes produce exact rational simplex outputs and pass the standalone
verifier; 100-digit decimal objective checks supply an independent numerical
cross-check. Saved results include the entire packet, all source data,
certificates, encoding/decoding/verification time, logical rational component
bits, and peak Python allocations.

| Case | Mixed complete packet bits | Uniform complete packet bits | Reduction |
| --- | ---: | ---: | ---: |
| Sparse random, 64 sites | 752 | 752 | 0% |
| Sparse random, 1,024 sites | 864 | 872 | 0.92% |
| Dense uneven, 64 sites | 1,496 | 1,640 | 8.78% |
| Dense uneven, 1,024 sites | 14,536 | 17,000 | 14.49% |

The largest dense packet includes 632 fixed bits, 1,022 partition bits,
1,023 endpoint bits, 11,855 mixed index bits, and four padding bits.
This is different from the earlier **29.25% fractional-logit-only** result.
The shared geometry has another 45,777 logical numerator/denominator bits,
excluding a serialization or object layout; it must already be present in
this protocol. Sparse-case gains can disappear after packet overhead.

The uniform decoder remains faster. The water-filling decoder and the older
per-bit heap are compared on identical packets and return identical output.
Specialized timings use three-run medians; verification and allocation peaks
use one run. These are local Python measurements, not controlled hardware
throughput or energy benchmarks. Rational output component bits and traced
Python memory are reported separately from wire bits. A smaller packet need
not minimize computation, resident memory, or the actual instance error.

The comparison establishes a scoped communication–computation tradeoff
against the specified uniform and per-bit-heap baselines. General compression,
adaptive certificate-specific error allocation, different partitions,
multi-block lower bounds, real optimization workloads, and a novelty audit
remain open. No state-of-the-art quantization, PAVA, or distributed-learning
improvement is claimed.
