# External arithmetic, verification cost and the sampling contract

Cycle 8, 16 December 2026. This compares the [dyadic sampler](dyadic_sampling.md)
with GMP and MPFR inside the same learner, then formalizes the classical
CDF-error-to-loss link. The comparison is between numerical kernels and
proof-producing implementations, not published external sampling algorithms.
It supplies no claim of a new transcendental algorithm or unrestricted
optimization complexity improvement.

## Numerical contract

All five modes preserve the same canonical `2^24`-atom perturbation law:
dyadic eager, GMP exact eager, MPFR eager, MPFR lazy, and MPFR eager with
minimum certificate degree for a specified analytic envelope. They use the
sixteen previous input cases, rates and action seeds without retuning.
All four eager action packets agree byte for byte. Lazy prefix purity
preserves the marginal policy while consuming a different bit stream.
Mathematical expectations assume independent fair bits; the saved PRNG
seeds are deterministic replay inputs, not physical entropy measurements.

GMP evaluates the original rational logarithm-series midpoint exactly.
MPFR uses directed input conversion, exponential evaluation, addition and
reciprocal operations to enclose the mathematical sigmoid. Its destination
precision is explicitly set, and the previous context is restored.
The software versions are gmpy2 2.2.1, GMP 6.3.0 and MPFR 4.2.1.

A context test exposed an integration mistake before benchmarking:
`gmpy2.floor` returns an MPFR value, not an arbitrary-size integer. At a
19-bit ambient precision it changed the canonical numerator `24082563700`
to `24082513920`. Exact numerator/denominator integer division replaces
that conversion. This is a misuse of the documented API, not a GMP defect.
The near-tie quantile and context restoration are regression tested.

## Turn a numerical interval into an independent certificate

An MPFR enclosure can be tighter than the existing rational reference
interval. Requiring it to contain that reference without any slack would
unnecessarily reject valid numerical outputs. Instead round its endpoints
outward to a grid of width `h=2^-w` and pad by one more cell on each side,
clipping to `[0,1]`.

Let the true CDF value be `f`, let `[a,b]` contain `f`, and let `[l,u]`
be a second enclosure containing `f` with width at most `h`. Then

\[
 [l,u]\subseteq[a-h,b+h],
\]

because `l≥f-h≥a-h` and `u≤f+h≤b+h`. For the rational Taylor/squaring
reference, put `x=|z|/2^s≤1/2` and `κ=2^s`. Its width is at most

\[
 W_N=\frac{\kappa x^N}{4(N+1)!}.
\]

The geometric exponential remainder is at most `x^N/(N+1)!`, the
exponential lower endpoint is at least one, squaring multiplies log-width
by `κ`, and the sigmoid is `1/4` Lipschitz. Choosing `W_N≤h` therefore
guarantees reference containment in the padded interval.

The standard-library verifier reconstructs that reference and checks actual
containment. It imports no GMP, MPFR, NumPy or actor code. Accepted records
are checked independently of the external numerical library; a deliberately
corrupted `exp` output is rejected. This does not constitute a formal proof
of either numerical library or the Python checker.

The GMP exact baseline computes the rational reference with compiled
arithmetic and rounds its endpoints outward. It needs no padding. Both
baselines emit the same certificate format used by the earlier dyadic code.
MPFR precision counters describe requested destination precision; internal
guard precision and library workspace are not observable through this API.

## Certificate degree as a receiver resource

The control MPFR baseline tries degrees 8, 12, 16, and so on. The experimental
variant instead selects the smallest positive `N` satisfying `W_N≤h`.
For `x>0`, `W_(N+1)/W_N=x/(N+2)<1`. The certificate records the selected
degree; the independent checker verifies its bound and the failure of its
predecessor. Zero inputs and analytic tail certificates are separate cases.

The degree is optimal **for this sufficient analytic envelope**, not for
the actual reference interval or total runtime. The MPFR CDF endpoints and
canonical quantile are unchanged. Extra exact arithmetic and checking the
optimality claim also cost work. This explicitly tests a smaller mathematical
certificate against its complete execution/verification cost.

Across the eager seeded trajectories, mean reference degree falls from
11.50–11.67 to 9.27–9.34, about twenty percent. The verified pipeline wins
on eight cases and loses on eight, with median speed ratio 1.002. This
experiment establishes envelope optimality, not a consistent speed gain.
The extra optimality checks are included in these timings.

## Three distinct computation contracts

The artifact retains three-run rotated-order medians for both warm actor
execution and warm actor-plus-independent-trace-verification. It also retains
one complete fresh-process job per mode/input. That job includes parent
input-file staging, interpreter/import costs, decoding, the actor, independent
trace checking, the common expected-policy and geometry/resource audit,
proof serialization and hashing. Its phases are reported separately.

The complete JSON proof contains the input, actor, exact audit, common
policy interval and resource bounds. Its bytes and SHA-256 are checked;
this JSON is not claimed to be a compact wire protocol. Action packets
still contain 1,376 bits at 64 rounds or 4,448 at 256 rounds. Proof transport
time, network framing and energy are unmeasured.

Initial memory measurements used `getrusage(RUSAGE_SELF).ru_maxrss`.
An isolated reproduction showed a child reporting 139,520 KiB from that
counter while its current executable's `VmHWM` was only 8,396 KiB: the
counter inherited the parent's pre-exec high-water mark. Those measurements
were rejected as comparisons of kernel memory use.

All eighty cold jobs were rerun using `/proc/self/status:VmHWM` after proof
serialization. The lifetime `rusage` value remains separately labeled.
Current RSS and its high-water mark are checked for consistency. These
measurements include native allocations and shared resident pages; they
are neither kernel-only heap sizes nor unique physical memory. Timing/RSS
are instrumented observations, not mathematically certified measurements.

## Results and limitations

There are 80 independently audited traces and 8,960 decisions. MPFR eager
is faster than dyadic eager on fourteen of sixteen warm actor comparisons:
speed ratios range from 0.885 to 1.823, median 1.324. It wins only nine
complete fresh-job comparisons; their one-run median ratio is 1.023.
Startup and verification erase many actor-only differences.

MPFR lazy beats MPFR eager on thirteen of sixteen verified pipelines, with
median speed ratio 2.818 (range 0.826–6.962). It wins twelve complete cold
jobs. Thus a slower producer can be preferable when its prefix certificate
is cheaper to verify. This is a result for the specified fresh-sampling
and proof contracts, not a claim about all samplers or optimizers.

| Input, seed 0 | MPFR eager actor ms | Eager verified pipeline ms | Lazy verified pipeline ms | Eager / lazy complete-job s |
| --- | ---: | ---: | ---: | ---: |
| Alternation, 256 actions, 64 rounds | 10.938 | 112.822 | 16.205 | 0.334 / 0.260 |
| Quadratic, 256 actions, 64 rounds | 10.087 | 196.405 | 133.245 | 3.214 / 3.370 |
| Nonconvex wells, 256 actions, 256 rounds | 44.792 | 484.705 | 304.040 | 1.426 / 1.023 |

On the quadratic row the common policy/resource audit alone takes about
2.9–3.0 seconds, overwhelming kernel differences. MPFR eager executable
high-water RSS ranges from 26.86 to 30.33 MiB, higher than the corresponding
dyadic processes. No simultaneous improvement in every resource is claimed.
The host, software versions, raw timing runs, process phases, proof bytes,
memory-counter source and source-case digest are saved.

These are exploratory local measurements on an uncontrolled virtual CPU.
Cold jobs have one timing observation per mode/input; there are no timing
confidence intervals or hardware-energy measurements. Comparisons with
Han–Hoshi, `librvg`, randomness recycling and industrial workloads remain open.

## Formal CDF-to-error connection

`Dynamics/OnlineLearning/CDFTransfer.lean` reuses Mathlib's existing
`Finset.sum_range_by_parts'` to prove the classical finite bound

\[
 \left|\sum_{i=0}^n(p_i-q_i)g_i\right|
 \leq D\sum_{i=0}^{n-1}|g_i-g_{i+1}|,
\]

assuming equal total mass and prefix-CDF discrepancies at most `D`.
The theorem also sums different `D_t` and variations over finite time.
For the existing two-action scalar-FPL model, Lean proves directly

\[
 |\operatorname{Regret}_{\mu}(d)-\operatorname{Regret}_{\nu}(d)|
 \leq D\sum_t |d_t|
\]

under a uniform discrepancy bound on the two finite scalar-law CDFs.
This refers to the actual recursive expected-loss/comparator definition,
not an assumed regret-transfer premise. Four regression examples include
a sharp three-action constant and an attained one-round regret difference.
These are established discrepancy/variation tools, not original minimax
claims. The spectral identification, full spectral upper regret proof,
CDF Taylor routines and complete Python programs remain outside this Lean
module. The source manifest and cycle validation record exact proof scope.

## A necessary next baseline: sharing one perturbation

Fresh per-round sampling is imposed in this comparison. For an oblivious
full-information input, states and the comparator are fixed independently
of the sampled actions. Using one perturbation `Z` throughout gives
`E sum_t g_t(a_t(Z)) = sum_t E g_t(a_t(Z))`, the same expected loss as
fresh draws with the same marginals. Thus expected regret is unchanged.
This is the established coupling/linearity principle behind one-time FPL;
it must be benchmarked before making an oblivious-input optimality claim.

It can change total random-bit consumption, reuse quantile setup, and alter
variance and adaptive-adversary behavior. The current finite-law lower
bound constrains support and expected regret, not independent draws per
round. Implementing this baseline, formally connecting its pathwise finite
expectation to the existing model, and testing the limits of reuse are next
priorities. The present fresh-sampling study establishes no lower bound
requiring `T B` random bits.
