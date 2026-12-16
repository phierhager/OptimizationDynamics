# Implicit finite laws and certified variable-depth sampling

Cycle 6, 16 December 2026. This extends the [scalar spectral-policy
connection](ordered_learning.md) and its [finite-law lower
bound](finite_perturbation_lower_bound.md). Interval sampling and variable-length
random-bit generation are established ideas; the research contribution here
is a checked composition with exact scalar-FPL scores, quantile approximation,
and adaptive numerical comparisons. External priority is unresolved. The
proofs below are written proofs, with independent exact instance checks;
they are not new Lean theorems.

## The law, representation and policy

Let `M=2^B` and `v_j=(j+1/2)/M`, for `0≤j<M`. The earlier table generator
constructs dyadic `z_j` of precision `B+10` satisfying

\[
 |\sigma(z_j)-v_j|\leq \delta_B:=1/(256M).
\]

The entry formula uses rational logarithm and exponential enclosures. It
can be evaluated at one index without constructing the other entries.
The extracted `learning.quantile_entry` preserves the old saved 64-entry
table exactly. Its CDF enclosure is independently checked at executed leaves.
The midpoint error implies strict ordering of the `z_j` and CDF discrepancy
at most `129/(256M)`. For 1-Lipschitz losses on a unit interval, the earlier
transfer theorem bounds the extra expected regret by `129 T/(256M)`.

An eager implicit sampler draws `B` bits, evaluates one entry and selects
the smallest maximizer of the exact scores. It already avoids a literal
`M`-entry table. The lazy sampler is compared with this baseline. The
support-size lower bound constrains the number of possible perturbations;
it does not require storing all of them. In particular, it is not an
exponential-memory lower bound.

For integer cumulative loss numerators `C_i`, scale `q`, and grid
`x_i=i/(n-1)`, multiplying all original scores by `n-1` gives

\[
 s_i(z)=-\eta C_i/q+iz.
\]

Action `a` wins on the interval `(L_a,U_a]`, with

\[
 L_a=\max_{i<a}\frac{\eta(C_a-C_i)}{q(a-i)},\qquad
 U_a=\min_{i>a}\frac{\eta(C_i-C_a)}{q(i-a)}.
\]

Missing endpoints are infinite. Strictness at the lower endpoint and
inclusion at the upper implement the smallest-index tie rule. Each extremum
is proposed with floating point, then checked against every site by exact
integer cross-products. An invalid proposal falls back to rational extrema.
Likewise, a proposed action is never accepted on floating-point evidence.
Checked int64 bounds and a big-integer score fallback cover large rates.

## Prefix purity and equal-law sampling

After `m` bits the uniform prefix determines the probability interval
`I=[j/2^m,(j+1)/2^m]`, of width `h=2^-m`. Enclose both finite boundary
CDFs with rational intervals of width at most `h/64`. Accept action `a`
only if the left endpoint of `I` is at least the upper enclosure of
`σ(L_a)` and its right endpoint is at most the lower enclosure of `σ(U_a)`.

Every cap-`B` completion has its midpoint at distance at least `1/(2M)`
from the endpoints of `I`. Its CDF error is only `1/(256M)`. Therefore
its actual `σ(z_j)` lies strictly inside `I`, and its exact action is `a`.
This proves purity for **every** completion, including finite-law atoms
that might coincide with other score crossings. At depth `B`, if no cell
is accepted, evaluate that entry and choose the exact maximizer directly.
Thus the actor's eager and lazy procedures implement the same implicit law
and policy. Changing bit consumption changes the seeded trajectory; it
does not improve the policy's expected regret.

Each accepted prefix of length `m` has probability `2^-m`, exactly the total
mass of its `2^(B-m)` completions. These disjoint stopped prefixes partition
the full words, proving equality of action probabilities. Since stopping
depends only on bits already read and is bounded by `B`, the unused tail
of an independent fair-bit stream is again independent of the stopped
history. Reusing the backend word therefore preserves conditional sampling
on subsequent rounds; no unused completion bits need be generated.

Candidate discovery uses a midpoint float hint followed by the exact region
test. If the CDF enclosures do not certify its midpoint, the fallback evaluates
the depth-`m` implicit quantile and chooses its exact action. That point is
within `h/256` of the midpoint in probability coordinates. This error is
included in the stopping-depth argument below.

The independent verifier checks the prefix, both exact extrema and CDF
enclosures, or the capped leaf's CDF radius and score maximum. Its leaf
contract allows any dyadic value inside the stated CDF radius. It does not
recompute the actor's canonical logarithm rounding or prove that program
correct in Lean. Purity is valid for this entire quantile family; the
program-level equal-law identity also uses the shared deterministic entry
formula, exhaustive small-word tests and the saved-table regression.

## Expected bits, worst-case bits and numerical work

Fix a round's cumulative losses and let `s≥2` be the number of active lines
in its upper score envelope, equivalently vertices of the checked lower hull
of `(i,C_i)`. There are `s-1` finite CDF boundaries. Write `N≤B` for the
number of requested bits. A cell farther than `h/64+h/256` from every
boundary has one action throughout, its midpoint fallback chooses that
action, and the CDF enclosures certify it. Each boundary can affect at most
three depth-`m` cells, since that extra margin is less than `h/2`.
Consequently, for `1≤m<B`,

\[
 \Pr(N>m)\leq\min(1,3(s-1)2^{-m}),\qquad
 \mathbb E N\leq\min\{B,\lceil\log_2(3(s-1))\rceil+2\}.
\]

For the expectation, sum the tail probabilities, including `Pr(N>0)=1`,
and bound the geometric tail after `ceil(log2(3(s-1)))`. This is a
conservative support bound, not a claim of optimal expected bit cost.
Exhaustive small trees check both policy equality and the depth-tail bound.
For adaptive histories the same statement holds conditionally on the past,
assuming fresh independent fair bits. Seeded PRNG outputs are reproducible
experimental inputs, not a proof of physical randomness.

The cap remains a worst-case bound. There is no conflict with the Lean
fixed-law obstruction: `M` remains `2^B`, while some decisions examine fewer
bits. The source retains unused bits from each 64-bit backend word. Saved
artifacts count requested bits, generated backend bits and final unused
padding, which is at most 63 bits. These are API-level counts, not measured
physical entropy or energy.

Region discovery uses `O(n)` exact comparisons per attempted depth. Eager
evaluation uses one quantile calculation and one score maximum. Fewer bits
can therefore require more comparisons and larger rational intermediates.
No unit-cost arithmetic or free transcendental oracle is assumed in the
runtime measurements.

## Rounded comparison inputs

Only CDF query inputs are rounded; loss state and score comparisons are exact.
For a rational crossing `r`, round it to a nearest dyadic `r̃` with precision
`p=m+6`. If an exponential enclosure gives `[a,b]` for `σ(r̃)`, the earlier
Lean-proved `1/4` sigmoid Lipschitz bound gives

\[
 \sigma(r)\in[a-|r-r̃|/4,\ b+|r-r̃|/4]\cap[0,1].
\]

The added width is at most `2^(-p-2)=h/256`, leaving positive room within
the `h/64` budget for the exponential remainder. Queries whose exact
denominator is already short retain their exact input. Large-magnitude
inputs use rational tail bounds. Cached enclosures are reused only if they
meet the current depth's width requirement. The verifier reconstructs the
enclosure independently using direct rational powers and factorials.

Four guard bits are insufficient for this budget: at `m=1`, crossing
`3/64` rounded to `1/16` at precision five spends the entire `h/64` width
on input rounding. Any nonzero series remainder then fails. A regression
test rejects this approach. Six guard bits are a conservative feasible
choice; their optimality is not asserted.

## Expected-policy audit without an exponential table

For each exact hull crossing `r`, independently enclose `σ(r)` between `l,u`
and round outward to precision `B+12`. Since each quantile CDF is within
`δ_B` of its midpoint, the number of law atoms at or below `r` is between

\[
 \left\lfloor M(l-\delta_B)+\tfrac12\right\rfloor
 \quad\text{and}\quad
 \left\lfloor M(u+\delta_B)+\tfrac12\right\rfloor,
\]

clipped to `[0,M]`. The saved enclosures make this count gap at most one.
Summation by parts along the hull then gives a rational interval for total
expected regret, with signs handled separately for each loss difference.
This interval applies to all midpoint-local laws allowed by the certificate,
and hence to all three actor modes. Seven of the eleven saved inputs give
identical upper and lower regret values. The remaining intervals have width
below `1.1e-8`. This is a deterministic interval audit, not a Monte Carlo
estimate and not enumeration of all `2^24` atoms.

## Saved measurements

`results/lazy_frontiers.json` contains complete compressed input bytes,
33 traces and independent audits for eleven synthetic, oblivious,
1-Lipschitz full-information inputs, horizon 64. Every mode uses cap 24
and the same dyadic rate, the rounded classical choice
`sqrt(8 log(2)/64)`. This high-accuracy cap is an experimental parameter;
no claim is made that every application needs it. Times are local three-run
medians including certificate construction. Allocation peaks and independent
verification times are measured separately.
The recorded environment is Python 3.12.14, NumPy 2.3.5, Linux x86-64 on a
virtualized Intel Xeon Platinum 8573C host; CPU contention and frequency are
not controlled. These timings require broader replication.

| Input | Max active support | Eager / rounded-lazy bits per round observed | Eager / rounded-lazy online ms |
| --- | ---: | ---: | ---: |
| Reversed alternation, 16 actions | 2 | 24 / 1.547 | 53.849 / 6.350 |
| Reversed alternation, 256 actions | 2 | 24 / 1.547 | 67.652 / 12.990 |
| Nonconvex wells, 256 actions | 4 | 24 / 3.500 | 52.837 / 50.961 |
| Quadratic, 64 actions | 64 | 24 / 6.516 | 47.195 / 93.031 |
| Quadratic, 256 actions | 256 | 24 / 8.672 | 55.099 / 134.697 |
| Moving absolute loss, 1,024 actions | 62 | 24 / 4.516 | 46.776 / 64.228 |

Observed requested-bit reductions range from 63.87% to 93.55%. The sparse
alternating traces request 99 bits and generate 128, compared with eager
1,536 requested/generated bits. The densest quadratic trace requests 555
and generates 576; its rounded lazy implementation is about 2.44 times
slower. No saved lazy trace reaches the worst-case cap: the largest depth
is 16. These single-seed means do not estimate the expected depth with a
confidence interval; the preceding bound is the separate mathematical claim.

At 256 quadratic actions, query-input rounding reduces the largest measured
region-CDF returned-rational numerator-plus-denominator size from 10,124 to 7,476 bits and
median time from 165.739 to 134.697 ms. It does not reduce every timing:
at 64 quadratic actions the rounded mode is slower. These counters measure
returned numerators plus denominators for region queries, not maximum
arithmetic working precision. Quantile internals are charged in time and
traced allocation, but are outside those region-query counters.

All modes use the same 1,376-bit action-only transcript format. Complete
feedback input, proof transport and application framing are additional
resources. Traced allocation peaks are higher for lazy mode on every saved
input; it retains comparison witnesses. The 128 MiB number for a literal
int64 table is **calculated**, never allocated or presented as a measured
baseline. Both implemented baselines avoid it already. No energy, hardware
mixed-precision benefit, industrial speedup or state-of-the-art sampling
claim is established.

The specific prior-art targets are Han–Hoshi's interval algorithm,
Saad–Lee's `librvg` CDF-based samplers and Draper–Saad's randomness-recycling
implementation, recorded in the bibliography. The authors' pinned READMEs
were read, but paper hypotheses and implementations have not yet been
audited or benchmarked. Retaining unused bits from backend words here is
ordinary buffering; it is not their more general recycling of random
information after sampling.

The next substantive test is a mode-selection rule with a verified cost
model, compared with optimized eager generation and those established
samplers on more horizons and seeds. A full stopping-time Lean proof and
the matching spectral upper guarantee remain open. The inaccessible shtuka
primary sources supply no assumptions to these results.
