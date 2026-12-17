# Cached root evaluation in complete optimization workers

This integration reduces named root-provider operands on structured inputs,
but the complete-worker results do not establish a new general optimization
Pareto frontier. The strongest earlier shared-scalar control remains better
on the ordinary common-radical inputs.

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

The following frozen-source measurements retain time, memory and proof
regressions. Energy, physical communication, AI and industrial outcomes are
not measured.

## Admitted complete-worker evidence

All **396 complete workers**, **132 shared proofs** and **14,280 quota
certificates** admit. Every selection in this fixed cohort is certified
exact; all price intervals meet their requested absolute accuracy. The largest
reported interval is `1709/131072`. The 96 v3 configurations contain 34,791
cached provider records, including 104 direct factor transfers and 602
residual records (80 from factor seeds). The 21,736 charged filtered fallbacks
are retained. These counts aggregate distinct configuration proofs, before
threefold worker repetition; they are not numbers of new theorems.

Every complete-wall median below is in **seconds**. `L` means the unchanged
legacy path policy, `E` expanded GMP, `C` coordinate-residual GMP and `A`
arithmetic-factor GMP. `8` starts adaptively at eight bits; `F` uses the
full-accuracy matrix and its output reuse. `GP` and `GO` are the earlier
primitive and orientation-aware Gaussian shared-scalar routes. A dash means
the predeclared comparison does not apply, not a zero running time.

| Input | L8 | LF | E8 | EF | C8 | CF | A8 | AF | GP | GO |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| irregular-16-s2201 | 0.124345 | 0.131925 | 0.123705 | 0.116010 | 0.121776 | 0.133270 | 0.136876 | 0.121868 | — | — |
| irregular-32-s2202 | 1.270138 | 0.840629 | 1.248384 | 0.847731 | 1.448987 | 0.945320 | 1.392335 | 0.870918 | — | — |
| irregular-32-s2202-g128 | 1.272741 | 0.866342 | 1.241944 | 0.911460 | 1.314038 | 0.913429 | 1.282537 | 0.869936 | — | — |
| irregular-32-s2202-g1024 | 1.181160 | 0.900589 | 1.298694 | 0.866468 | 1.248908 | 0.842902 | 1.315639 | 0.911955 | — | — |
| irregular-32-s2202-g4096 | 1.600333 | 1.364360 | 1.656042 | 1.350884 | 1.725890 | 1.377270 | 1.583764 | 1.382466 | — | — |
| square-irrational-ties-g128 | 0.074781 | 0.075762 | 0.081933 | 0.085093 | 0.075363 | 0.090353 | 0.079470 | 0.077989 | — | — |
| pell-runner-x3363 | 0.075215 | 0.078331 | 0.082502 | 0.087305 | 0.079227 | 0.092103 | 0.083553 | 0.074098 | — | — |
| irrational-runner-H16 | 0.078438 | 0.076592 | 0.075404 | 0.079269 | 0.085035 | 0.072725 | 0.073846 | 0.080589 | — | — |
| irrational-runner-H128 | 0.075991 | 0.077555 | 0.084760 | 0.073261 | 0.081179 | 0.087382 | 0.080579 | 0.082722 | — | — |
| proportional-radical-tie | 0.068030 | 0.086307 | 0.095428 | 0.083353 | 0.080634 | 0.085896 | 0.094975 | 0.103393 | — | — |
| integer-band-runners-H1024-n64 | 0.148867 | 0.167484 | 0.128090 | 0.124296 | 0.125132 | 0.115357 | 0.119775 | 0.129157 | — | — |
| integer-band-runners-H4096-n256 | 0.766513 | 0.762118 | 0.820507 | 0.785324 | 0.816037 | 0.783947 | 0.752268 | 0.808205 | — | — |
| integral-circle-16-g1024 | 0.126699 | 0.130703 | 0.146330 | 0.122458 | 0.130309 | 0.119383 | 0.124075 | 0.119490 | 0.086319 | 0.082604 |
| integral-circle-32-g4096 | 0.908778 | 0.863265 | 0.934962 | 0.826340 | 0.884355 | 0.960425 | 0.919963 | 0.914563 | 0.239997 | 0.237947 |
| integral-circle-16-g1024-fine | 0.124408 | 0.123252 | 0.128534 | 0.126154 | 0.140100 | 0.165097 | 0.145356 | 0.145405 | — | — |
| integral-circle-32-g4096-fine | 1.044644 | 1.020017 | 1.019933 | 1.094354 | 1.049048 | 1.001832 | 1.068879 | 1.129836 | — | — |

### Fine-accuracy shared-factor control

For the 32-vertex `H=4096` fine control, the literal output numerator still
needs **8,217 bits**. Factored residuals reduce both producer and checker
named root-provider operands from **16,440 to 8,248 bits**. They replace the
large physical root calls while retaining 65 small classification calls,
whose inputs need at most 30 bits. Coordinate residuals alone leave those
large physical fallbacks in place.

The following counters concern the root provider, not whole-program peak
precision. Recognition and class arithmetic, opaque native internals and
serialization buffers have separate costs. The sum of root input lengths is
a diagnostic counter, not a bit-operation complexity bound. `—` marks a v3
provider counter unavailable under the legacy protocol.

| Resource | LF | EF | CF | AF |
| --- | ---: | ---: | ---: | ---: |
| Complete wall median, s | 1.020017 | 1.094354 | 1.001832 | 1.129836 |
| Named producer operand bits | — | 16440 | 16440 | 8248 |
| Named checker operand bits | — | 16440 | 16440 | 8248 |
| Provider root-kernel calls | — | 101 | 93 | 65 |
| Largest root input, bits | — | 16440 | 16440 | 30 |
| Sum of root input lengths, bits | — | 593615 | 462119 | 1855 |
| Factor-residual records | — | 0 | 0 | 28 |
| Literal output numerator bits | 8217 | 8217 | 8217 | 8217 |
| Output denominator bits | 4105 | 4105 | 4105 | 4105 |
| Complete proof bytes | 667718 | 766607 | 746915 | 678183 |
| Sampled VmHWM median, bytes | 23867392 | 25145344 | 25120768 | 24793088 |
| Construction median, ms | 354.810 | 414.509 | 380.095 | 421.350 |
| Independent admission median, ms | 556.831 | 567.107 | 520.304 | 587.782 |
| Serialization/hash median, ms | 9.150 | 13.027 | 12.664 | 9.368 |

The arithmetic full-accuracy policy has **11.53 percent fewer proof bytes**
than expanded GMP and **1.40 percent less sampled VmHWM**, but takes
**3.24 percent more median complete time**. It is also
**12.78 percent slower** than coordinate-residual GMP and has
**1.57 percent more proof bytes** than the legacy full-accuracy control.
Phase medians are separate and need not sum to a median total. Native setup
is included in construction. The table gives a scoped precision/representation
tradeoff, not uniform performance improvement.

| Policy | Raw complete-wall range, s | Raw sampled VmHWM range, bytes |
| --- | ---: | ---: |
| LF | 0.976999–1.032913 | 23,683,072–23,867,392 |
| EF | 1.060532–1.201031 | 25,120,768–25,174,016 |
| CF | 0.971533–1.545472 | 25,116,672–25,133,056 |
| AF | 0.961720–1.152808 | 24,776,704–24,825,856 |

Three shared-host observations and overlapping ranges do not establish
statistical significance. Input generation, normalization, DP/certificate
work and independent admission remain substantial costs after large roots
are removed. No energy or hardware instruction-count conclusion follows.

### Earlier shared-scalar controls and retained failures

On the ordinary 32-vertex common-radical input, the older orientation-aware
Gaussian route takes **0.237947 seconds**, versus **0.914563** for arithmetic
full-accuracy evaluation. It also uses **407,361 versus 521,665 proof bytes**
and **16,977,920 versus 24,682,496 sampled VmHWM bytes**. Both older Gaussian
routes win all three of these complete resource measures on both ordinary
circle inputs. Those controls combine scalar sharing with their existing
specialized path certificates; this experiment does not isolate which part
accounts for their advantage.
This prevents interpreting the new provider as a framework-wide advance for
common-radical optimization.

The older route's 512-bit output cap excludes the fine controls. Removing
that engineering cap and comparing one shared scalar at matching fine
accuracy is an explicit remaining control, not an impossibility result.

Arithmetic evaluation is slower than expanded GMP on **7 of 16** adaptive
comparisons and **12 of 16** full-accuracy comparisons. It is slower than
its corresponding uninstrumented legacy path control on **11 of 16** and
**12 of 16**, respectively. Against coordinate residuals it wins eight and
loses eight under each decision policy. All regressions remain in the table.

On the largest near-tie band, coordinate and arithmetic providers execute
the same root branches: uniform evaluation uses six cached records and no
provider root kernel, while reusing three numerical values from the decision
matrix. Both use 8,213-bit named operands versus expanded GMP's 16,403 bits;
the literal output numerator is still 8,202 bits. Arithmetic's adaptive
median is 0.752268 versus 0.816037 seconds for coordinate residuals, but their
raw ranges overlap and no factor seed is used. That difference is not
attributed to the new shared-factor rule. Full-accuracy arithmetic is slower
than both coordinate residuals and the uninstrumented control on this input.

![Complete-worker resource tradeoffs with the earlier shared-scalar controls](../../research/spectral_precision/results/root_evaluation_resources.svg)

The [PNG](../../research/spectral_precision/results/root_evaluation_resources.png)
and SVG show ordinary and fine accuracy on the same 32-vertex placement,
with linear axes from zero. Error bars are raw minima and maxima, not
confidence intervals. All other inputs remain in the full table and ledger.

### Reproduction and integrity

Frozen measurement source is
`210d819111325dcb0d858b1f004377ba8e0ef447`. The ledger binds **43 project
Python sources and 15 Lean support files** by current hashes, immutable Git
blobs and source ancestry. Historical ledgers retain their original source
revisions and mathematical payloads. This new study has no historical-source
exception. Python is 3.12.14, gmpy2 2.2.1 and GMP 6.3.0 on Linux x86-64;
bit-identical native binary builds are not asserted.

The archive is **9,451,923 bytes**, SHA-256
`11740fa2ed359d0903fb9b3b4b010b1c72ce0f9039296a1f4411d8fe5ba681a5`.
Its **56,790,058-byte** canonical JSON has SHA-256
`687e3336dfba7e4016fce129ce7ae512de46f08d8ac36ccad682212e64d34e5c`.
Every original worker's stdout bytes and digest are reconstructible. Archival
proof sharing and gzip occur outside all worker timings.

Run `benchmark_root_evaluation.py` in a separate checkout of that frozen
source after installing `requirements-numerical.txt`. It refuses to overwrite
an existing ledger. `audit_root_evaluation_resources.py` uses the standard
library, imports no producer and checks every saved proof and worker receipt.
`plot_root_evaluation_resources.py` uses the optional pinned plotting
requirements. CI admits the saved ledger and tests source/commit forgeries,
changed roots and arithmetic counts, prices, clocks, memory and raw output
bindings. The existing full regression suite and theorem checks remain
separate from measured workers.

## Permanent theorem and independent replay

`OptimizationDynamics.Precision.RootProductSeed.scaled_product_floor_iff`
has permanent ID **`ODR-1ab95cc385ab541e8f051fead59733ec`**. Its source
revision is `51922725a320925da8a2d58d111c60a5a39c7d5d`. The registry records
`literature_formalization` and `not_claimed`, with natural parameters and
zero cases explicit. Unknown authorship remains empty; neither provenance
nor mathematical verification supplies an attribution or publication approval.

Native `leanchecker` accepted the library and regression modules. Nanoda
independently accepted 2,144 logical declarations in the targeted theorem
dependency closure with no errors. Only `propext`, `Classical.choice` and `Quot.sound`
were permitted; no skip or compiler-trust option was used. Export SHA-256:
`b0656543e4d43bd3f06102ba0c091c36fd63e8fbcf1601321fb2e31abaa50391`.
The exporter is pinned at `076e8e57707e813375e8f9da8bf989799ace9680` and
Nanoda at `7aa17cf6d5aca6a298db935f5a317076db2d1e25`. The dependency count
does not count new results or establish computational performance.
