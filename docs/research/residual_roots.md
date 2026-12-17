# Residual roots and literal numerical output

The numerical output stage in [the exact-product study](squared_selection.md)
still forms large shifted radicands. A supplied near-square representation
can avoid that intermediate. The following component guarantees compile in
Lean; the Python batch evaluator and its separate square-inequality checker
are executable evidence. They do not formalize the complete polygon solver.

## Contract and exact certificate

An input is a natural integer part `r`, a natural remainder `d <= 2r`, and
fractional precision `p`. It denotes the exact real number `sqrt(r²+d)`.
Let `t=2^p`. Output consists of the **literal integer numerator**
`k=floor(t sqrt(r²+d))`, its grid exponent, and a flag distinguishing an
exact grid point from the interval `[k/t,(k+1)/t]`. Canonical hexadecimal
stores the ordinary numerator; it is not an offset encoding.

Writing `k=rt+u`, the exact certificate is

\[
u(2rt+u)\le dt^2<(u+1)(2rt+u+1).
\]

`ResidualRoot.residual_iff` proves equivalence with the natural square root.
It holds even at zero parameters. Expanding the two squares and cancelling
their shared term proves it directly from Mathlib's `Nat.eq_sqrt`.

For positive `r,t`, the seed condition gives `u<t` and the rational bracket

\[
L=\left\lfloor\frac{dt}{2r+1}\right\rfloor
\le u\le
A=\left\lfloor\frac{dt}{2r}\right\rfloor.
\]

When `A<=L+1`, test the residual product at `A` and subtract one exactly
when that product exceeds `dt²`. `ResidualRoot.single_correction` proves
this rule returns the exact scaled root. If the bracket is wider, the
executable uses an expanded integer-root fallback. All methods share
the zero-remainder and zero-fractional-bit shortcuts.

The one-correction rule is not universal: `r=1,d=2,t=16` returns 31 if used
without the bracket condition, while the correct floor of `16 sqrt(3)` is
27. A Lean regression proves the failure. No search budget is silently
assumed sufficient.

## Precision envelope

`ResidualRoot.near_square_bit_envelope` assumes

\[
H\ge9,\quad 2^H\le r<2^{H+1},\quad d\le4,
\quad t=512\,2^H.
\]

For the exact correction it proves, using `Nat.size` as binary length:

- `u<=1024` and the rational bracket has width at most one;
- every tested product `j(2rt+j)`, `j<=1025`, needs at most `2H+22` bits;
- the literal floor numerator needs at least `2H+10` bits;
- the expanded radicand `(r²+d)t²` needs at least `4H+19` bits.

The upper endpoint test uses `j=u+1`; the candidate uses `j=A`. The bracket
bounds ensure both fall in the stated range. All other named nonnegative
residual operands are bounded by those products or their factors. Thus
this implementation has `2H+O(1)` explicit arithmetic operands, matching
the `Omega(H)` size of its required literal output. The constant gap is
not claimed optimal. Both residual and expanded heights remain linear in
`H`; their leading constants differ. This is a precision result for this
representation and family, not an unrestricted computational or optimization
lower bound.

Ordinary shifted-root kernels can internally use adaptive precision and
discard unnecessary remainder limbs. The explicit radicand comparison is
not a bound on their internal limb allocation or operation count. Offset,
symbolic and compressed representations have different output costs.

## Written bit-complexity consequence

For `n` supplied near-squares in the stated band, literal construction and
independent admission can use `O(nH)` bit operations and `O(nH)` stored bits.
This is a written cost-model argument, not a Lean theorem about the Python
runtime. The family takes `p=H+9`, so its interval width is at most `2^(-H-9)`.

Both quotient estimates are at most 1024. Binary long division therefore
needs at most eleven quotient-bit steps, each comparing or subtracting
`O(H)`-bit integers. The remaining products have an at-most-eleven-bit
factor; shifts, additions and comparisons likewise take `O(H)` work.
Only a constant number of these operations occurs per root. The checker
uses the same bounded-factor inequalities, without an integer-root call.
Parsing and writing ordinary hexadecimal numerators, and bytewise hashing,
also take `O(H)` work per root. Holding the complete batch and serialized
proof uses `O(nH)` space; no streaming-memory claim is needed.

Conversely, the required `n` literal numerators each have at least `2H+10`
bits. Writing the prescribed output takes `Omega(nH)` bit work and output
bits. The construction and admission thus match this format-specific work
bound in order. This is not a lower bound for compressed, shared or symbolic
packets, and does not prove optimal memory for a streaming interface.

The pinned CPython division implementation explicitly retains schoolbook
division for small quotients because that case is linear. Its source loop
has a bounded number of quotient digits and a linear scan of divisor digits.
This supports the implementation interpretation; it is not an independent
formal proof of CPython, its allocator or elapsed wall time. The general
root/remainder and small-quotient division ingredients remain classical.

## Algorithms, controls and measurement protocol

`residual_roots.py` implements five policies without changing any earlier
measured source. `verify_residual_roots.py` imports no producer and uses no
integer-root kernel. Expanded certificates are checked by two squares;
residual certificates by the displayed recentered inequalities.

| Policy | Construction | Admission |
| --- | --- | --- |
| expanded-math | Python `math.isqrt` on the expanded shifted radicand | Expanded square inequalities |
| expanded-gmp | GMP through gmpy2, including Python/native conversions | Expanded square inequalities |
| seeded-math | Form the unshifted radicand, recover its integer part with Python, then use the residual rule or fallback | Residual or expanded square inequalities |
| seeded-gmp | Same recovery control with GMP | Residual or expanded square inequalities |
| structured-residual | Use the supplied seed directly, then residual rule or fallback | Residual or expanded square inequalities |

Recovering a seed is deliberately a separate control. No free decomposition
of an arbitrary input radicand is asserted. Shared trivial branches avoid
giving the residual method credit for known exact squares or zero precision.

Nine deterministic batches include magnitude bands from `H=8` to `16384`,
mixed magnitudes, large remainders, excess requested precision and trivial
seeds. Each policy runs in three fresh processes with rotated order. Wall
time includes interpreter startup/imports, input construction, all root
work and conversion, independent admission, full proof serialization and
hashing, and stdout transport. Parent readmission and gzip archival sharing
are outside the timed worker. Fresh processes do not imply flushed caches.

Named explicit arithmetic bit heights exclude opaque Python/GMP kernel
internals, serialization buffers and interpreter allocations. Sampled
`VmHWM` after proof serialization includes the interpreter and shared pages;
it is not guaranteed to be the final lifetime peak or unique physical memory.
All complete worker objects are reconstructible from their archived shared
proofs and raw receipts. Numerical component measurements cannot be claimed
as complete optimization-solver improvements.

## Admitted numerical evidence

All **135 workers** audit: nine batches, five policies and three rotated
fresh-process repetitions. The archive contains 45 deterministic shared
proofs, **4,160 root certificates across those configurations**, and receipts for 12,480
certified root outputs across the complete workers. Among the unique
certificates, 1,902 use the fast residual branch, 402 use its charged
fallback and 320 use the shared trivial seed branch. Expanded controls
account for the other 1,536 certificates.

Every complete-wall median below is in **seconds**. Raw runs, proof bytes,
operand counts, memory samples and phase clocks for every cell remain in
the admitted ledger. Three repetitions do not establish confidence intervals
or a statistical speed ranking.

| Batch | Expanded Python | Expanded GMP | Seed recovery Python | Seed recovery GMP | Supplied seed residual |
| --- | ---: | ---: | ---: | ---: | ---: |
| near-squares-H8 | 0.064645 | 0.076720 | 0.057211 | 0.059836 | 0.067534 |
| near-squares-H128 | 0.058119 | 0.068841 | 0.058407 | 0.059821 | 0.055667 |
| near-squares-H1024 | 0.078025 | 0.078906 | 0.081424 | 0.068921 | 0.064283 |
| near-squares-H4096 | 0.114861 | 0.120611 | 0.088258 | 0.086355 | 0.079251 |
| near-squares-H16384 | 0.317308 | 0.287044 | 0.250188 | 0.203452 | 0.160934 |
| wide-remainders-H1024 | 0.066883 | 0.078157 | 0.069855 | 0.076238 | 0.070556 |
| excess-fractional-H128-p2048 | 0.079120 | 0.075950 | 0.062109 | 0.079557 | 0.059522 |
| mixed-magnitudes | 0.143098 | 0.128078 | 0.126344 | 0.116605 | 0.101355 |
| trivial-seeds-H4096 | 0.063227 | 0.071974 | 0.074227 | 0.080133 | 0.074647 |

On the largest batch, the supplied-seed method has median **0.160934 seconds**
versus **0.203452** for the strongest seed-recovery control, using GMP:
**20.90 percent less complete-worker time**. Their observed ranges are
0.147509–0.189848 and 0.196262–0.209591 seconds. Compared with expanded GMP,
median time is **43.93 percent lower**. These are measurements on the stated
shared host and synthetic numerical contract.

The largest named operand falls from **65,555 to 32,789 bits**; the literal
output still needs **32,778 bits**. The structured method makes no root-kernel
calls on this batch. Its sampled VmHWM is **17,301,504 bytes**, versus
18,743,296 for seeded GMP (**7.69 percent less**) and 18,817,024 for expanded
GMP. Native-library loading and allocator behavior are included in process
memory; these observations cannot be attributed solely to scalar bit bounds.

The proof is **1,589,611 bytes**, **2,373 bytes / 0.15 percent larger** than
the expanded GMP proof. The residual correction witness is additional
metadata. Time and precision improvements therefore do not imply that every
resource improves.

### Largest magnitude band: complete resources

| Resource | Expanded Python | Expanded GMP | Seed recovery Python | Seed recovery GMP | Supplied seed residual |
| --- | ---: | ---: | ---: | ---: | ---: |
| Producer operand bits | 65,555 | 65,555 | 32,789 | 32,789 | 32,789 |
| Checker operand bits | 65,555 | 65,555 | 32,789 | 32,789 | 32,789 |
| Largest root-kernel input bits | 65,555 | 65,555 | 32,769 | 32,769 | 0 |
| Root-kernel calls | 128 | 128 | 128 | 128 | 0 |
| Fast residual certificates | 0 | 0 | 128 | 128 | 128 |
| Literal output bits | 32,778 | 32,778 | 32,778 | 32,778 | 32,778 |
| Complete proof bytes | 1,587,239 | 1,587,238 | 1,589,615 | 1,589,614 | 1,589,611 |
| Median sampled VmHWM bytes | 17,956,864 | 18,817,024 | 17,301,504 | 18,743,296 | 17,301,504 |
| Construction median, ms | 105.635 | 54.034 | 76.800 | 32.380 | 6.564 |
| Admission median, ms | 102.863 | 118.480 | 76.579 | 75.417 | 70.048 |
| Native setup median, ms | 0.001 | 2.633 | 0.001 | 1.647 | 0.001 |
| Serialization/hash median, ms | 9.723 | 10.123 | 7.644 | 7.736 | 8.004 |

Phase medians are taken separately and need not sum to a median total.
Construction after native setup takes 6.564 milliseconds for the supplied
seed, 32.380 for GMP seed recovery and 54.034 for expanded GMP. Thus the
observed construction difference persists after setup is accounted for;
these phases include representation, resource counters and certificate
construction, rather than timing a native root kernel alone.

| Policy | Raw complete-wall range, seconds | Raw sampled VmHWM range, bytes |
| --- | --- | --- |
| expanded-math | 0.314236–0.318013 | 17,956,864–17,956,864 |
| expanded-gmp | 0.274931–0.322950 | 18,780,160–18,825,216 |
| seeded-math | 0.235620–0.345197 | 17,301,504–17,301,504 |
| seeded-gmp | 0.196262–0.209591 | 18,726,912–18,808,832 |
| structured-residual | 0.147509–0.189848 | 17,301,504–17,301,504 |

![Complete numerical worker precision and sampled-memory tradeoffs](../../research/spectral_precision/results/residual_root_resources.svg)

The [PNG](../../research/spectral_precision/results/residual_root_resources.png)
and SVG use linear axes from zero. Error bars show raw minima and maxima
of three workers, not confidence intervals.

### Retained losses and scope

The supplied-seed median is slower than expanded Python on **three of nine**
batches: `H=8`, wide remainders and the trivial-seed control. The `H=8`
batch needs six fallbacks per residual policy; both wide-remainder and
excess-fractional-precision batches need 64. Seed-recovery policies charge
both their initial and fallback roots, giving 128 root calls on each of
those latter batches.

All five trivial-seed policies perform the same mathematical arithmetic,
yet their measured medians differ. Likewise the excess-precision batch has
no fast residual certificates despite a lower supplied-seed median. Those
differences cannot establish a benefit from residual arithmetic. Startup,
serialization and scheduling remain substantial costs, especially on small
batches; overlapping ranges and regressions are retained.

This largest batch has 128 distinct near-squares. The earlier three-site
optimization fixture has only three distinct selected root classes and
reuses its decision matrix. Transferring the numerical method to a complete
optimizer requires preserving those caches, charging seed acquisition and
comparing the full-accuracy reuse control again. **No complete polygon-solver,
AI, industrial, energy or physical-network improvement is measured here.**

The executable caps batches at 256 roots, integer-part length at 32,769 bits
and fractional precision at 32,768 bits. The written work argument describes
the same arithmetic family before these engineering caps. Alternative
compressed or symbolic output protocols can avoid the literal-output lower
bound. In particular, these power-of-two-heavy values compress strongly:
gzip archival compression is outside the timed raw-output interface.

### Reproduction and integrity

Frozen measurement source is
`c5e148706f7342ca85074c24ffe500f88e654086`. The ledger binds four project
Python source files and the supporting Lean module by current hashes,
immutable Git blobs and source ancestry. Python is 3.12.14; native workers
use gmpy2 2.2.1 and GMP 6.3.0. Runtime versions identify the libraries;
bit-identical native binary builds are not asserted.

The archive `residual_root_resources.json.gz` is **160,425 bytes**, SHA-256
`a23cb66e10bb9cc22f82df58e012707a6e4e819e1e0ab87f129ce6498cd737b5`.
Its **15,882,890-byte** canonical JSON has SHA-256
`2980c3f547babe11e5a004163d14ea741a4a30a9adaac086386851f4a1c8dd43`.
Every original worker object is reconstructed with its exact stdout byte
count and hash. Sharing repeated proofs in the archive changes neither
measured serialization nor the reported complete proof size.

`audit_residual_resources.py` uses only the standard library and imports no
producer. Run the benchmark from a separate checkout of its frozen source,
installing `requirements-numerical.txt`; it refuses to overwrite an existing
ledger. `plot_residual_resources.py` uses the existing optional Matplotlib
requirement. Continuous integration admits every saved worker and tests
changed roots, source revisions, arithmetic receipts, native setup, clocks,
byte counts and hashes.


## Permanent results and independent replay

| Declaration in `OptimizationDynamics.Precision.ResidualRoot` | Permanent ID | Assessment |
| --- | --- | --- |
| `residual_iff` | `ODR-050b931f2669591893eb4431135b415a` | Classical formal interface; originality not claimed |
| `single_correction` | `ODR-a20c4d7328f053aebd7ddc9d3b5ecdd4` | Classical quotient/correction interface; originality not claimed |
| `near_square_bit_envelope` | `ODR-609e7782483350e68974d2d6c9f33434` | Restricted resource profile; unassessed priority, low confidence |

Proof source revision is
`8798990d7c45b661121cc1a9fc7d16d251d1ebca`. Native `leanchecker` accepted
the library and regression modules. A targeted export of all three interfaces
was independently accepted by Nanoda: **4,250 logical dependency declarations**,
no errors, and only `propext`, `Classical.choice` and `Quot.sound` permitted.
This counts the dependency closure, not new mathematical results.
Export SHA-256 is
`81143e0ff0052caf84d401ffbadd45c722f7c0cc573ecb10282885c65baaf51c`.
The exporter revision is `076e8e57707e813375e8f9da8bf989799ace9680`;
Nanoda is `7aa17cf6d5aca6a298db935f5a317076db2d1e25`.
The runtime and complete numerical program remain outside those kernel proofs.

## Literature and originality

Recentered square remainders, integer-root inequalities, quotient estimates
and one-step corrections are classical. The pinned CPython 3.12.14 source,
`Modules/mathmodule.c` lines 1487–1570, describes adaptive integer Newton
iteration, its final correction and a pre-existing Lean correctness proof.
The pinned GMP manual's **Square Root Algorithm** section gives Zimmermann's
recursive square-root/remainder method, division estimate and correction.
Their general algorithms are credited and are not claimed as discoveries.

The local contribution is a checked numerical interface, an explicit
near-square resource envelope, and a comparison charging seed recovery,
native controls and literal output. The envelope's external priority is
unassessed; its elementary ingredients limit any originality claim. The
primary Zimmermann and Bertot–Magaud–Zimmermann reports are reading targets,
not sources represented as already read. See [the bibliography](BIBLIOGRAPHY.md)
and [pinned source manifest](sources.json) for actual reading scope.
