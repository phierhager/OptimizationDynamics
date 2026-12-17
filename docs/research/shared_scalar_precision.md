# Shared-scalar numerical accuracy and representation

The [complete root-provider study](root_evaluation.md) left a necessary
comparison open: the established Gaussian route already shares one scalar
across all quota prices, but its numerical interface caps fractional output
precision at 512 bits. This wrapper composes its existing **algebraic**
certificate with independent numerical admission. The earlier interface,
geometry solver, proof history and measured sources remain unchanged.

This is a recognized common-radical specialization, not a new geometric
oracle or a general-purpose optimization method. Scalar sharing and the
root/enclosure arithmetic are classical. Priority of the complete executable
composition is unassessed; neither the engineering cap extension nor smaller
intermediate operands establishes mathematical novelty or a general frontier.

## Numerical contract

The independently checked algebraic certificate supplies natural coefficients
`K_q`, a positive denominator `a` and a natural scalar radicand `c`. The exact
quota prices are `K_q sqrt(c)/a`. A single scalar interval supplies literal
rational price endpoints for **every** quota at absolute tolerance `epsilon`.
Compressed ranges in the earlier algebraic representation are expanded,
including receivers coincident with the anchor or with one another.

The dyadic policy chooses the smallest nonnegative `p` satisfying
`max(K_q)/(a*2^p) <= epsilon`, admits the ordinary integer root numerator,
and multiplies that checked scalar interval by each coefficient. Exact scalar
and zero-price cases skip unnecessary fractional precision under every policy.
Seed acquisition, failed tests, native setup and all literal outputs remain
part of the complete worker. The new provider allows up to 16,384 fractional
bits internally; Python's decimal integer conversion limit is an additional
literal-serialization constraint. The fixed cohort stays within both limits.

`shared_precision.py` reuses `gaussian_oracle.solve(..., output="algebraic")`
and the existing root provider. `verify_shared_precision.py` imports no
producer and calls no root kernel. It independently verifies the algebraic
certificate, root records, branch/precision choice and literal intervals.
Dyadic precision is admitted with two exact integer inequalities: the
supplied exponent must meet the error budget and its predecessor must fail.
This replaces a linear number of rational comparisons in the exponent.
It is a bound on comparison count, not constant bit work; operands still
grow with requested accuracy. Additional checker operands are reported.
The surrounding established geometry verifier still has its own arithmetic
and root costs; this is not a rootless complete-program claim.

## Rational enclosure control

For a checked seed `c=r²+d`, `r>0`, `0<=d<=2r`, classical square-root
inequalities give

\[
r+\frac d{2r+1}\le\sqrt c\le r+\frac d{2r},\qquad
\left(r+\frac d{2r}\right)-\left(r+\frac d{2r+1}\right)
=\frac d{2r(2r+1)}.
\]

`RationalRoot.near_square_enclosure` proves both endpoints and the exact
width in Lean. Its assumptions are explicit; a remainder outside the seed
range can invalidate the lower endpoint. The zero-price branch uses its
exact trivial certificate separately. This theorem is a classical formal
interface and makes no mathematical originality claim.

The rational control accepts when

\[
\max_q K_q\,d\,\operatorname{den}(\epsilon)
\le \operatorname{num}(\epsilon)\,a\,(2r)(2r+1).
\]

It then needs no fractionally scaled integer root. The literal scalar
endpoint numerators are `2c+r-d` and `2c-d`, avoiding a repeated large square
of `r`. Failure uses the same residual/GMP dyadic fallback as its matched
control. The exact width check is independently reproduced. For `c=2`,
`max(K_q)=2`, `a=1`, the boundary `epsilon=1/3` accepts; a smaller tolerance
fails and refines. These are accuracy tests, not a claim of optimal interval
representations. Rational endpoints may store more bits at ordinary accuracy.

Named scalar operands include explicit branch tests and literal endpoint
products. The separate root-provider counter includes its root arguments and
residual products. Neither observes opaque Python/GMP/Fraction internals,
whole-program peak precision or instruction count. Width is evaluated from
the certified residual formula rather than subtracting two large prices.

## Predeclared experiment

Twenty-four inputs use 16- and 32-vertex integral-distance circles multiplied
by `((2^H+1),1)`, with `H` in `{8,128,1024,4096}`. Each runs at absolute
tolerance `1/64`, `1/(64*2^H)` and `1/(64*2^(2H))`. The final accuracy regime
retains failed rational/residual shortcuts. Two more inputs have an exact
shared scalar and four coincident sites with zero prices. All 26 are retained.

Every input compares one shared expanded Python root, one shared expanded
GMP root, shared residual/GMP evaluation, the rational-enclosure fallback
policy, and the unchanged general full-accuracy path optimizer. Both earlier
Gaussian numerical frames are also retained wherever their existing cap
permits: 18 inputs, including exact and zero shortcuts. All new scalar policies
use the same primitive algebraic certificate; its geometry is checked against
the earlier primitive route. Differences between the shared and general path
engines are not attributed to scalar-root arithmetic alone.

Three fresh processes per configuration run in fixed rotated order:
**498 complete workers**, **166 deterministic proofs**, and **11,700 quota
outputs**. Wall time includes interpreter/imports, generation, all
normalization/optimization and seed discovery, lazy native setup/conversions,
accepted and failed scalar tests, literal output, independent checking, full
serialization/hash and stdout transport. Parent admission and archive
sharing/compression are excluded. Fresh processes do not imply flushed caches.

Every full stdout object is reconstructible; raw clocks, proof bytes and
sampled memory are retained for all repetitions. `VmHWM` is sampled after
proof serialization and before stdout, includes interpreter/shared pages,
and need not be the lifetime peak or exclusive physical memory. The source
closure is frozen before timing and bound by live hashes, original Git blobs
and ancestry. The benchmark refuses to overwrite evidence. No speedup is
claimed before complete-worker admission. Published-solver, energy, physical
communication, AI and industrial improvements are outside this experiment.

## Literature and formal scope

Pinned Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`,
`Mathlib/Analysis/Real/Sqrt.lean` lines 166–245, supplies the inspected square
identity, nonnegativity and order interfaces. The enclosure follows by
factoring `(sqrt(c)-r)(sqrt(c)+r)=d` and bounding the second factor. The
CPython and GMP sources already credited in the [bibliography](BIBLIOGRAPHY.md)
remain the numerical-kernel comparisons. No exhaustive external priority
search, human review or full Python formalization is implied.

Newton and continued-fraction enclosures can offer different accuracy and
representation tradeoffs. They remain relevant before any optimality claim
for the displayed rational policy. The present experiment compares its
declared policies, rather than exhausting rational representations.

## Permanent theorem and independent replay

`OptimizationDynamics.Precision.RationalRoot.near_square_enclosure` has
permanent ID **`ODR-cb62abd1565a561f8e7695f23ab3ffb7`**. Its proof source
is `0d3f09312c45b783e96ce435bbe3f68785593041`. The registry records a
literature formalization with originality not claimed; unknown authorship
remains empty. Mathematical verification does not approve publication.

Native `leanchecker` accepted the theorem and regression modules. Nanoda
independently accepted **11,302 logical declarations** in the targeted
theorem's dependency closure with no errors, permitting only `propext`,
`Classical.choice` and `Quot.sound`. There was no skip or compiler-trust
option. This is a dependency count, not new mathematical results.

Export SHA-256 is
`5ad27caf8ce1f283232390d3b3e266495bd53938706e6856b5d1bfca4d53f305`.
The exporter is pinned at `076e8e57707e813375e8f9da8bf989799ace9680` and
Nanoda at `7aa17cf6d5aca6a298db935f5a317076db2d1e25`. The complete numerical
program remains outside these kernel proofs.
