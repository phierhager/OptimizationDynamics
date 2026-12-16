# Arithmetic cost and boundary geometry in finite-policy sampling

Cycle 7, 16 December 2026. This continues [implicit-law sampling](lazy_sampling.md)
on the same finite scalar-FPL policy. The principal computational change is
directed rounding on a dyadic work grid. A second result sharpens the
support-dependent expected-bit bound using the span of the policy's CDF
boundaries. Both have written proofs and exact independent checks. They are
not new Lean theorems; external priority for the compositions is unresolved.
Directed rounding, range reduction and interval sampling are established
ingredients (Higham; Han–Hoshi; Knuth–Yao). The pinned MPFR manual documents
directed rounding and its `mpfr_can_round` decision interface; the
same-endpoint rounding test is not a new numerical principle.

## A local denominator obstruction for the exact rational kernel

Let `x=m/2^p`, where `m>0` is odd and `p≥1`, and let

\[
 S_N(x)=\sum_{k=0}^N x^k/k!,\qquad
 f=\frac{S_N(x)^{2^s}}{1+S_N(x)^{2^s}},\qquad N\geq1.
\]

The reduced denominator of `S_N(x)` has 2-adic valuation
`pN+v₂(N!)`. Therefore the reduced denominator of `f` has binary length
at least

\[
 2^s\bigl(pN+v_2(N!)\bigr)+1.
\]

**Proof.** Write the Taylor sum over common denominator `2^(pN) N!`.
Its numerator's final term is `m^N`, which is odd; every earlier term has
a factor of two. Reduction can cancel only an odd factor, proving the
valuation formula. If the reduced sum is `a/b`, its powers are coprime,
and `gcd(a^(2^s),a^(2^s)+b^(2^s))=1`. Thus the reduced denominator of
`f` is exactly `a^(2^s)+b^(2^s)`, at least `2^(2^s v₂(b))`.

This is a representation obstruction for that exact Taylor/squaring
calculation. It is not a lower bound against other transcendental kernels
or optimization algorithms. It explains why exact rational CDF intermediates
can be large even when only a short probability enclosure is required.
The argument uses elementary integer parity; it does not transfer an
arithmetic-tensor or shtuka theorem to optimization. Exact regression cases
check the denominator bound and the much shorter dyadic endpoints.

## Directed dyadic CDF enclosures

For `z`, choose the least `s≥0` with `x=|z|/2^s≤1/2`, and set the integer
work unit `M=2^w`. Starting with exact term `M`, propagate lower/upper term
bounds by floor/ceiling division after multiplying by `x/k`. Sum the
term bounds through order `N`. Add `ceil(upper_term_N/(N+1))` to the
upper sum, then perform `s` outward-rounded squarings. Map the resulting
exponential endpoints through `t/(1+t)`, round outward to the same grid,
and reflect for negative `z`.

For `0≤x≤1/2`, the Taylor remainder is at most

\[
 \frac{T_N x/(N+1)}{1-x/(N+2)}\leq \frac{T_N}{N+1},
 \qquad T_N=x^N/N!.
\]

Every directed step preserves the lower/upper ordering. The resulting
CDF interval therefore contains the earlier exact rational reference
interval, whose geometric remainder is tighter. The independent checker
reconstructs that reference using direct powers and factorials and checks
containment. It imports no dyadic actor code or recurrence. A forged
endpoint is rejected. This is stronger than comparing with a floating
approximation to a sigmoid.

There is an explicit width guarantee. Put `κ=2^s`. For `N≥1`,

\[
 \operatorname{width}\leq
 \frac{\kappa x^N}{4(N+1)!}
 +\frac{\kappa(N+1)+2}{2^w}. \tag{1}
\]

**Proof.** Each term bound differs from the exact scaled term by less than
two work units: its error obeys `e_k≤e_(k-1)/(2k)+1`, with `e_0=0`.
The initial exponential width is at most
`T_N/(N+1)+(4N+2)/M`. All lower exponential endpoints stay at least one
in real units. In logarithmic coordinates each rounded squaring adds
at most `2/M` to the width, so after squaring the log-width is at most
`κ` times the initial width plus `2(κ-1)/M`. Apply the already Lean-proved
`1/4` sigmoid Lipschitz bound and add `2/M` for final endpoint rounding.
This gives (1), with a conservative final constant.

For region queries at depth `m≤24`, non-tail inputs have `|z|≤32`, hence
`κ≤64`. Work precision `w=m+20` and order `N=24` suffice even after the
earlier optional input-rounding width `2^-m/256`:

\[
 2^m\operatorname{width}_{\rm total}
 \leq \frac{16}{25!}+\frac{1602}{2^{20}}+\frac1{256}
 <\frac1{64}.
\]

Thus adaptive orders `8,12,16,20,24` terminate within this supported range;
the larger work-limit branch is defensive. Exact zero and large-input
tail cases retain their separate certificates. The new benchmark uses
exact query inputs; rounding them remains available and enclosed.

The integer arithmetic also has a size bound. For `8≤w≤128`, `N≤64`,
the initial exponential upper bound is below `4M`. If `u_j` is its normalized
upper bound, `(u_(j+1)+1)≤(u_j+1)^2`, giving `u_s<5^(2^s)`.
Minimal range reduction has `2^s≤max(1,4|z|)`. Consequently the kernel uses
`O(N+s)` integer steps with operand lengths
`O(w+|z|+ℓ+log(N))`, where `ℓ` is the input rational's bit length.
This statement includes input multiplication/division and squaring products;
it is not a unit-cost arithmetic claim or a bound on the entire learner.
The final CDF endpoints each have denominator dividing `2^w`.

## Preserve the canonical quantile, including difficult rounding cases

Changing a quantile by one grid step can change a finite policy. The new
generator preserves the old algorithm's exact series order and rounded
logarithm midpoint, rather than accepting any CDF-local perturbation.

Reduce the rational odds to `[1,2)` with exponent `k` and write
`y=(reduced-1)/(reduced+1)`. Let `A_N(y)` be the truncated atanh log series
and `R_N(y)` its earlier tail bound. The original midpoint is exactly

\[
 A_N(y)+kA_N(1/3)+\tfrac12\{R_N(y)+kR_N(1/3)\}.
\]

Its interval width is `R_N(y)+|k|R_N(1/3)`. Checking this exact tail formula
selects the same least even order as before, without summing a large
rational series. For `B≤32`, `|k|≤33`, `y≤1/3`, and
`34 R_16(1/3)<2^-44`, so order 16 suffices. Sum individual series terms
with integer floors and ceilings at work precision `B+26`. If both midpoint
endpoints round to the same `B+10`-bit logit, that integer is canonical.
Otherwise use the original exact rational midpoint. No distance-from-tie
assumption is needed.

A bounded search found a nontrivial fallback: `B=24`, index `13463174`,
canonical numerator `24082563700`. It is now a fixed regression case.
No saved benchmark trajectory triggers this fallback; correctness does not
depend on that empirical observation.

This example also exposes a semantic pitfall. An independent order-40
logarithm enclosure proves that the true log-odds rounds to numerator
`24082563701`, one above the original canonical midpoint's rounded value.
Both values satisfy the CDF budget. Set `η=2` and a preceding bounded
two-action loss `(0,d)`, with `d=(2*24082563700+1)/2^36`. On this draw the
original quantile selects action zero and the correctly rounded true logit
selects action one. The artifact includes the exact witness, independently
checked through the high-order log enclosure and both score comparisons.
A correctly rounded mathematical function can be a valid alternate law
while failing to preserve the original finite program's policy. This is
not a defect in MPFR; the two computations target different quantities.

The CDF witness uses work `B+24`. The midpoint/rounding logit error gives
CDF error at most `5*2^(-B-15)`. At order 24 the sum of this error and
the bound (1) is below `1/(256*2^B)` for all `B≤32`, because

\[
 \frac5{2^{15}}+\frac{1602}{2^{24}}+\frac{4096}{25!}<\frac1{256}.
\]

The independent checker now reconstructs the original exact midpoint and
its rounding for every executed leaf, including older rational-mode leaves.
It also verifies the claimed logarithm order when provided. A nearby
noncanonical value is rejected even if it meets the old CDF-radius contract.
This closes the earlier leaf-validation gap; whole-program Lean verification
and canonical correctness on unexecuted words remain written proofs.

## A stronger expected-bit bound from boundary clustering

Fix a round and let `q_1≤...≤q_(s-1)` be its finite envelope boundaries
in probability coordinates. Let `R_m` mean that no pure cell has been
accepted after `m` prefix bits. The prior proof shows that failure cells
lie within `5*2^-m/256` of those boundaries.

If the boundary set is covered by `r` probability intervals with total
length `D`, then at most `D*2^m+3r` depth-`m` cells can be affected.
Indeed an interval expanded by that margin intersects at most its length
divided by the cell width, plus three cells. Hence

\[
 \Pr(R_m)\leq\min(1,D+3r2^{-m}). \tag{2}
\]

This retains numerical-enclosure and finite-quantile margins; exact CDF
comparisons are not assumed free. For a single cover interval, all boundaries
lie between the first and last hull crossings `a≤b`. The sigmoid Lipschitz
bound supplies the **rational, computable** certificate

\[
 D\leq \min(1,(b-a)/4).
\]

No additional transcendental evaluation is needed for this span bound.
Combine it with the older singleton cover to obtain
`p_m=min(1,3(s-1)2^-m,D+3*2^-m)`. In particular full-prefix sampling has

\[
 \mathbb E N\leq\sum_{m=0}^{B-1}p_m
 \leq \min\{B,BD+4,\lceil\log_2(3(s-1))\rceil+2\}.
\]

These are classical interval-cover ingredients composed with the certified
spectral-policy sampler. The result strengthens the previous local
support-only bound; priority relative to interval-sampling entropy bounds
has not been established. It is not an entropy-optimality theorem.

Dense support need not imply expensive sampling. On the uniform grid,
cumulative losses `f(x)=a x²`, `a>0`, give all `n` active lines and distinct
crossings `ηa(x_i+x_(i+1))`. Yet `D≤ηa/2`, so expected depth is at most
`4+Bηa/2`, independent of `n`. This supplies a counterexample to selecting
eager mode solely because the hull has many vertices.

The saved audit records every round's exact hull support and rational span
bound. Averaging the conditional bounds gives an auditable expected-bit
bound for each entire oblivious input. This is offline audit information;
its discovery/verification work is charged separately and does not serve
as free online mode-selection advice.
On the small-amplitude dense quadratic cases the new average expected-bit
upper bound is `3.500775`, versus `11.49405` from the maximum-support-only
tail sum. Both cases have all 256 lines active after the first round.

## A bounded-prefix hybrid and its limits

The hybrid tries at most `c≤B` prefix levels. If none is accepted, it reads
the remaining `B-c` bits of that **same** word and evaluates its canonical
entry. No restart, discarded word or data-dependent change of law occurs.
Conditional purity and canonical leaves preserve the policy exactly.
The expectation bounds assume independent fair bits. Seeded PRNG trajectories
are reproducible experimental inputs to that model.

With `p_m` from (2) or the combined bound above,

\[
 \begin{aligned}
 \mathbb E[\text{prefix attempts}]&\leq\sum_{m=0}^{c-1}p_m,\\
 \Pr(\text{fallback after }c)&\leq p_c,\\
 \mathbb E[\text{requested bits}]&\leq
 \sum_{m=0}^{c-1}p_m+(B-c)p_c.
 \end{aligned}
\]

At `c=B`, the fallback event may still occur; its extra-bit coefficient
is zero. These bounds cap comparison attempts, not wall-clock latency or
all quantile work. Float-proposal fallback, integer sizes and proof retention
remain charged. A fixed cutoff is a resource tradeoff, not a universally
faster algorithm.

## Measured outcomes

`results/hybrid_frontiers.json` contains 16 cases, 64 traces and 7,168 decisions:
eight family/dimension/horizon combinations, each with two input/action seeds.
Horizons are 64 and 256; action counts 64, 256 and 1,024; cap is 24. A
small-amplitude quadratic family tests dense but clustered boundary geometry.
Rates use the same classical bound-based dyadic choice in every mode.
Each case compares rational eager, dyadic eager, full dyadic lazy and dyadic
cutoff four. Three timing repetitions rotate mode order. All raw timings,
input bytes, certificates, allocation peaks and separate audit times remain.

The eager action packets agree byte for byte on every input and seed.
The standalone verifier reconstructs canonical leaves, checks dyadic/reference
containment and all prefix completions, and independently recomputes policy
expectation and both support/geometry resource bounds.

| Input, seed 0 | Rational eager ms | Dyadic eager ms | Full lazy bits / ms | Cutoff-four bits / ms |
| --- | ---: | ---: | ---: | ---: |
| Alternation, 256 actions, 64 rounds | 53.290 | 12.781 | 1.531 / 6.364 | 2.016 / 6.022 |
| Nonconvex wells, 256 actions, 64 rounds | 48.013 | 13.478 | 3.438 / 25.084 | 5.984 / 26.953 |
| Quadratic, 256 actions, 64 rounds | 49.530 | 14.713 | 8.328 / 60.421 | 22.312 / 57.682 |
| Small-amplitude quadratic, 256 actions, 64 rounds | 49.994 | 25.409 | 3.078 / 13.808 | 4.844 / 16.712 |
| Nonconvex wells, 256 actions, 256 rounds | 240.143 | 59.301 | 3.297 / 98.480 | 5.785 / 103.135 |

Dyadic eager is 1.97–4.31 times faster than rational eager across the saved
cases, with median ratio 3.36. Full lazy wins against this stronger eager
baseline on only five of sixteen cases; cutoff four also wins on five.
Cutoff four is faster than full lazy on seven cases and slower on nine.
Those outcomes reject a universal speed claim for early stopping or this
cutoff. Observed full-lazy bits range from 1.531 to 8.422; cutoff-four bits
range from 1.766 to 22.312. These single-stream means are separate from
the mathematical expected-bit bounds.

All measured dyadic CDF integer products fit within 108 bits, CDF work grids
use at most 48 bits, and logarithm-series products reach 626 bits. These
counters have explicit kernel scope; they are not whole-program maximum
precision or evidence of hardware mixed-precision acceleration. The larger
logarithm fallback has its own cost and a regression example. Traced online
allocation is higher for dyadic eager on every saved case. This implementation
retains additional certificate metadata; a streaming-memory advantage
is not measured.

All methods have the same expected policy quality and action-wire size;
the action packets contain 1,376 bits at 64 rounds or 4,448 at 256. Feedback
input, proof transport and application framing are additional resources.
The environment is Python 3.12.14/NumPy 2.3.5 on the recorded Linux Xeon
virtual host. CPU scheduling/frequency are uncontrolled, so these local
medians need broader replication. They compare specified Python kernels,
not optimized external samplers. No new minimax order, global Pareto
optimality, energy benefit or industrial improvement is established.

Next: test a geometry/cost-based mode rule against counterexamples and
optimized external interval/CDF implementations; measure streamed proof
memory; and formalize the full stopping and matching regret upper guarantees.
