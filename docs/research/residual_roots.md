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

The prospective benchmark is implemented; measured results must be admitted
before any runtime or memory improvement is asserted.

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
