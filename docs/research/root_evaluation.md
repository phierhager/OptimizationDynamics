# Cached root evaluation in complete optimization workers

The [residual numerical component](residual_roots.md) admits a near-square
root without forming its expanded shifted radicand. Its numerical timing
results do not establish a complete optimizer improvement. This study
integrates that arithmetic with the existing normalized path solver, retaining
unique-norm caching, complete decision histories and matrix/output reuse.

## Exact transfer of a shared remainder

Suppose an already classified norm is `k²` and the common physical metric
is `s²+d`, with natural parameters. For any natural integer scale `t`,

\[
\left\lfloor\sqrt{k^2(s^2+d)t^2}\right\rfloor=kst
\quad\Longleftrightarrow\quad kdt\le2s.
\]

`RootProductSeed.scaled_product_floor_iff` proves the equivalence, including
zero coefficient and scale. Expand the target as `(kst)²+k²dt²` and use
the two integer-square bounds. For positive `k,t`, the upper bound reduces
exactly to the displayed threshold. This is classical arithmetic; the
formal statement makes no claim of mathematical originality. For example,
`k=2,s=8,d=1,t=8` meets the threshold exactly; `t=16` fails and requires
a correction. Scaling an approximate root without this test is unsound.

The executable uses `t=2^p`. If the coefficient is known exact and the
checked shared remainder passes the threshold, it constructs the ordinary
literal numerator `kst`. Its nonexact flag is `d>0`. If that test fails but
`kd<=2s`, the identity

\[
k^2(s^2+d)=(ks)^2+k^2d
\]

supplies a valid near-square seed `r'=ks,d'=k²d`. The existing residual
bracket and one-correction rule then apply. A separate `factor_residual`
record identifies this branch only when the seed differs from the coordinate
seed. Failed bracket tests still call a charged expanded-root kernel. The
factor seed can work on balanced physical vectors for which the coordinate
remainder is too large; it does not require an axis-aligned placement. The
theorem does not show that every norm is a square, supply a common factor,
or eliminate all roots from geometry recognition and comparison.

## Executable interfaces and scope

`root_evaluation.py` caches by normalized norm, physical metric and precision.
It records coordinate seeds, exact rescalings, shared-factor transfers,
coordinate/factor residual corrections and expanded fallbacks separately. Seeds come from
the first coordinate difference encountered for a norm, plus the unit
direction for the shared scalar. This deterministic representative is not
an optimal search over all representations. Construction of physical
descriptors is charged, even if a transfer then succeeds.

`verify_root_evaluation.py` independently rebuilds those descriptors. It
imports no producer and uses square or residual inequalities, not a root
kernel, to admit each record. The outer path checker binds every use to
the admitted cache and rejects unused or missing records. The existing
recognition, class-comparison and path verification routines remain in use.
Thus zero **provider-checker** root calls do not mean a rootless complete
verifier. Component Lean proofs do not formalize the Python optimizer.

The versioned certificate is `robust-selection-v3`. Legacy v1/v2 payloads
remain byte-compatible; their archives retain the original Git source
bindings. Provider counts and named explicit operand heights describe actual
arithmetic in the provider, excluding opaque Python/GMP internals. Earlier
model counts are explicitly labeled `root_value_model`; hypothetical
expanded argument heights are not reported as operands actually formed.
Neither counter is a whole-program precision or instruction count.

## Predeclared complete-worker comparison

Sixteen fixed inputs retain all twelve [exact-product workloads](squared_selection.md)
and add integer-distance circles with 16 and 32 vertices. The latter are
multiplied by `((2^1024+1),1)` and `((2^4096+1),1)`, respectively. Their
normalized distances are integers while their common physical scalar is
nonintegral, isolating the additional square-factor information. Input
generation and all recognition work remain charged. These are structured
controls, not a distribution of industrial instances.

Both new placements also run at absolute tolerance `1/(64*2^H)`, with
`H=1024` or `4096`. These two added controls test factor residuals beyond
the zero-correction threshold. They were specified before any complete-worker
timing was collected; the initial fourteen-case cohort is retained. On the
circle inputs, exact normalized edges make both decision initializations use
zero fractional bits; only the physical output accuracy differs.

Each input compares adaptive eight-bit and full-accuracy one-pass decisions.
The two original policies carry no provider-descriptor overhead. Six v3
configurations combine those decisions with expanded GMP, coordinate-residual
GMP and arithmetic-transfer GMP. All v3 controls share exact/trivial shortcuts,
cache keys and independent inequality admission. The coordinate-only control
isolates the benefit of the additional arithmetic information. Differences
from v2 can also reflect the new certificate protocol and verification.

Two established Gaussian controls are additionally retained on each ordinary
circle input: primitive and orientation-aware frames. They already share one
scalar root across all prices. Their independent checker admits exact quota
selection and overlapping price intervals. Their existing 512-bit output
precision cap excludes the two fine-tolerance inputs; this is an engineering
limit, not a lower bound on the shared-scalar method. Lifting that cap and
comparing shared scalar evaluation at fine accuracy remains necessary before
claiming a new frontier for common-radical optimization. All earlier measured
Gaussian sources and their caps remain unchanged.

Each configuration runs in three fresh processes in a fixed rotated order:
Together with the twelve additional Gaussian workers, this gives 396 complete
workers. Wall time includes interpreter startup and imports,
generation, normalization, canonical seed acquisition, lazy native setup and
conversions, every solve and screen, numerical output, independent checking,
full proof serialization/hash and stdout transport. Parent readmission and
archive compression/sharing are outside that timing. No flushed-cache claim
is made. Native setup is included in construction rather than separately
timed. Lazy loading can avoid setup when no native kernel is needed.

Every raw stdout object is reconstructible from shared deterministic proofs
and complete receipts. The independent resource auditor checks immutable
Git/current source hashes, ancestry, fixed input hashes, all quota certificates,
backend-equivalent prices and decisions, clocks, sampled memory, proof sizes,
raw output digests and all three repetitions. `VmHWM` is sampled after proof
serialization and before stdout; it includes interpreter/shared pages and
need not be the lifetime peak or exclusive physical memory.

No complete-worker speedup is claimed before the frozen-source ledger is
measured and admitted. Time, memory and proof regressions will be retained.
Energy, physical communication, AI and industrial outcomes are not measured.

## Permanent theorem and independent replay

`OptimizationDynamics.Precision.RootProductSeed.scaled_product_floor_iff`
has permanent ID **`ODR-1ab95cc385ab541e8f051fead59733ec`**. Its source
revision is `51922725a320925da8a2d58d111c60a5a39c7d5d`. The registry records
`literature_formalization` and `not_claimed`, with natural parameters and
zero cases explicit. Unknown authorship remains empty; neither provenance
nor mathematical verification supplies an attribution or publication approval.

Native `leanchecker` accepted the library and regression modules. Nanoda
independently accepted the targeted theorem export and its 2,144 logical
dependencies with no errors. Only `propext`, `Classical.choice` and `Quot.sound`
were permitted; no skip or compiler-trust option was used. Export SHA-256:
`b0656543e4d43bd3f06102ba0c091c36fd63e8fbcf1601321fb2e31abaa50391`.
The exporter is pinned at `076e8e57707e813375e8f9da8bf989799ace9680` and
Nanoda at `7aa17cf6d5aca6a298db935f5a317076db2d1e25`. The dependency count
does not count new results or establish computational performance.
