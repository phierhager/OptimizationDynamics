# Shared randomness: a cheaper baseline and its feedback limit

16 December 2026; cycle 9, continuing `ade5955`. This is a scoped
accuracy/resource result for scalar FPL. One-time FPL and linearity of
expectation are established tools. The quantitative feedback attack and the
composition with the finite-law lower bound are locally derived candidates;
their external priority is unresolved. No new unrestricted minimax rate is claimed.

## The resource contract changes with the adversary

On a fixed full-information loss sequence, cumulative losses are independent
of the learner's actions. For any finite law `Q`, use the same scalar
`Z ~ Q` at every round, selecting the smallest maximizer of
`-eta*C_t(i) + x_i*Z`. Every round has the same marginal action distribution
as fresh draws. Therefore

\[
 \mathbb E_Q\sum_t g_t(a_t(Z))
 =\sum_t\mathbb E_Q g_t(a_t(Z)).
\]

The fixed comparator cancels, so expected external regret also agrees.
This statement applies on an arbitrary fixed finite grid, including the
collinear spectral policy. It says nothing about variance, tail probability,
adaptive losses, or equality of sampled trajectories.

`Dynamics/OnlineLearning/SharedPerturbation.lean` proves this identity for
the existing actual two-action path/loss model, including its tie convention.
The lower-bound module reuses the already checked finite-law theorem;
it does not duplicate that proof. A uniform law indexed by one `b`-bit word
now has **b total ideal random bits**, rather than `T*b`.

## A checked upper bound and the restricted total-bit frontier

Let `d_t` be signed endpoint-loss differences and suppose
`sup_r |F_Q(r)-sigmoid(r)| <= D`. Lean now proves

\[
 \mathbb E R_T\le {\log 2\over\eta}
       +{\eta\over8}\sum_t d_t^2+D\sum_t|d_t|.                 \tag{1}
\]

The proof reuses the existing binary log-partition smoothness theorem.
For `L(s)=log(1+exp(-eta*s))`, the one-step potential inequality is

\[
 \eta\bigl(\mathbb E\ell_t-\max(-d_t,0)\bigr)
 \le L(s_t)-L(s_t+d_t)+\eta^2 d_t^2/8+\eta D|d_t|.
\]

Summing and using `log(1+exp(x)) >= max(0,x)` gives (1).
`Convergence/OnlineLearning/ScalarLogistic.lean` checks the telescoping,
terminal comparator, CDF penalty, bounded-loss corollary, and shared-path
weighted expectation. No assumed regret inequality is left as a premise.
The smoothness/telescoping mechanism is classical.

For `|d_t|<=1` and `eta=sqrt(8 log(2)/T)`, the canonical midpoint law on
`M=2^b` sites from cycles 4–8 has the written construction guarantee
`D<=129/(256*M)`. Thus

\[
 {\mathbb E R_T\over T}
 \le \sqrt{{\log2\over2T}}+{129\over256M}.                  \tag{2}
\]

The existing Lean lower bound supplies a bounded oblivious sequence with
average expected regret at least `1/(4*(M+2))` when `T` is a positive
multiple of four. It now applies explicitly to complete shared trajectories.
Consequently, above a constant multiple of the classical `T^-1/2` term,
**Theta(log(1/epsilon)) total random bits** are sufficient and necessary
within this fixed-law, constant-rate scalar-FPL class. The lower bound
allows arbitrary sites/weights; sufficiency uses uniform midpoint quantiles.
It is not a lower bound for all online algorithms, variable laws, confidence
guarantees, or adaptive adversaries. Quantile discrepancy/construction is
proved on paper and independently checked on executed coordinates; the
complete numerical program is not Lean formalized. The prototype cap is 24.

## Exact causal feedback attack

The following argument quantifies a limitation even for continuous logistic
noise. It does not rely on the quantization error in (2). The adversary
chooses the current loss before observing the current action and only uses
earlier **zero-loss probe** actions. It knows cumulative signed loss, not
the seed or the hidden perturbation.

Fix publicly known rational `R>=0`, `eta>0`, and start with bracket
`(l,u]=(-R-eta/2,R+eta/2]`. Put

\[
 W_0=2R+\eta,\quad
 K=\lceil\log_2(W_0/\eta)\rceil,\quad
 W=W_0/2^K,\quad a=W/\eta\in(1/2,1].
\]

Move the signed state to `(l+u)/(2*eta)` using unit signed losses and one
fractional remainder. At that state, set the current loss to zero. A left
action means `Z<=midpoint`, so replace `u` by the midpoint; a right action
replaces `l`. Repeat for `K` probes, then move to state `l/eta`.
For every initial `Z` in `[-R,R]`, truthful probes retain `l<Z<=u`.

The first probe is already at state zero. Inter-probe movement in threshold
coordinates sums to `W_0/2-W`, and the final move is at most `W`. Hence total
absolute signed movement is at most

\[
 V=R/\eta+1/2.
\]

For `K=0` the single final move also satisfies this bound. Splitting moves
into bounded rounds adds at most one round per segment. All prefixes fit
inside the fixed horizon
`H=ceil(R/eta)+2*K+2`; pad unused prefix rounds with zero losses.
For `T>=H`, set `k=floor((T-H)/2)` and repeat `(+a,-a)` for `k` cycles,
then pad any last round with zero.

If `l<Z<=u`, each cycle costs the learner `2a` and either fixed endpoint `a`.
Outside that bracket, a cycle costs `a` and has zero regret increment.
Every prefix regret is at least `-V/2`, since the better fixed endpoint loses at
most half the total absolute movement. Thus, for any law with
`p=Pr(|Z|<=R)`,

\[
 \mathbb E R_T \ge p k a-V/2.                              \tag{3}
\]

For a law supported in `[-R,R]`, the bound holds pathwise with `p=1`.
For logistic noise, `p>=1-2 exp(-R)`. Taking fixed positive `R` and
`eta=Theta(T^-1/2)` makes (3) linear in `T`, using only `O(log T)` observed
probe actions. The loss moves, their finite rational precision and their
round cost are charged. Instantaneous arbitrary threshold access is not assumed.
The general causal theorem has a complete written proof here; it is **not
yet a Lean theorem**. Prior art on one-time FPL/adaptive adversaries must be
audited before assigning originality to this quantitative statement.

## The stronger full-feedback entropy baseline

A block-repeat attack does not establish a new unrestricted randomness lower
bound. Classical entropy and majority prediction already give a stronger
baseline when every realized **binary action** is observable and the
adversary may compute the learner's conditional action probabilities.
This elementary argument is reconstructed here, with no originality claim.

Given past actions, let `q_t` be the conditional probability of choosing the
left endpoint. Before the current action, assign loss one to the more likely
endpoint and zero to the other. The two fixed endpoint losses sum to `T`,
so their better total is at most `T/2` on every path. Binary entropy in bits
satisfies `h(q)>=2*min(q,1-q)`, by concavity on either side of `1/2`. Hence

\[
 \mathbb E\sum_t\ell_t(A_t)
 =T-\sum_t\mathbb E\min(q_t,1-q_t)
 \ge T-\tfrac12 H(A_1,\ldots,A_T).
\]

The chain rule is applicable because this adversary's losses are deterministic
functions of earlier actions; each loss vector is revealed after the current
action. If the learner's only randomness is a discrete source with Shannon
entropy at most `B` bits, its entire action sequence is a deterministic
function of that source, so `H(A_1,...,A_T)<=B`. Consequently

\[
 \mathbb E R_T\ge (T-B)/2.                                \tag{4}
\]

For adaptively consumed fair bits with almost-sure termination and finite
expected consumption, the terminal consumed words form a prefix-free tree.
Each word has probability `2^-length`, so its entropy equals expected
requested length. Thus (4) also implies at least `T*(1-2*epsilon)` expected
ideal bits for a uniform adaptive average-regret guarantee `epsilon`.
Generated padding is an additional implementation cost. The seed used to
reproduce a PRNG benchmark is not a physical entropy measurement.

This argument concerns one realized binary decision per round; a deterministic
learner allowed to play a convex mixture itself is a different action model.
Collinear scalar FPL plays endpoints on affine losses, so this binary hard
family also applies on its larger fixed grids. Differential entropy of a
continuous perturbation cannot be substituted for `B`: one continuous draw
can encode arbitrarily many fair bits. The explicit scalar probe attack also
applies to continuous logistic noise through its central mass in (3).
The entropy baseline permits an unbounded-computation adversary to calculate conditional
probabilities. The explicit attack (3) instead uses only `K` probe observations,
bounded rational state moves, and no conditional-probability oracle. That
feedback/work budget, rather than a stronger unrestricted regret rate, is
its relevant quantitative distinction. The entropy argument is written
mathematics, not yet a Lean theorem or a new saved experimental artifact.

There is a matching **order** of expected bits using classical interval
sampling when each current binary probability can be computed exactly.
For `q=k/2^b`, at most one uniform-prefix interval at depth `j` straddles
the cutoff; hence `Pr(N>j)<=2^-j` and `E N<2` for a nontrivial finite
dyadic cutoff. Fresh independent decisions use fewer than `2T` expected
ideal bits. Coupled with the conditional version of (1), this gives the
usual linear expected-bit order for adaptive regret in this action model.
Computing the exact finite-law CDF/counts is a separate, potentially expensive
resource. This is a classical comparison target, not a measured improvement
of the current sampler. It does not have a fixed two-bit worst-case cap.

In particular, a coarse lower bound obtained by repeating probes over
announced reuse blocks would not improve (4) under full action feedback.
Its potential relevance is a restricted observation/computation budget.
Adding block regret lower bounds against different block comparators would
also be invalid without a separate global-comparator argument. We retain
these as checks on the direction, not as discoveries.

A separate two-round stability argument yields a stronger **structural
refresh** result for announced scalar-reuse blocks, including continuous
sources. It gives regret at least `(T-m)/8` and, with the finite-law and
classical statistical bounds, a matching restricted frontier of order
`sqrt(T)+T/M+(T-m)`. It uses a single global comparator. See
[the complete proofs and continuous-noise audit](perturbation_refresh.md).
The distinction is the held-scalar representation, not a larger Shannon-bit
requirement than the classical baseline.

## Exact all-outcome evidence

`adaptive_attack.py` tests the bounded canonical 8-bit law, `R=7`, and
dyadic rates. The independent standard-library checker reconstructs causal
prefixes, verifies all 256 shared atoms, and separately enumerates every
fresh-noise feedback history. Fresh expectations use branch probabilities
from zero-loss probes; movement actions are ignored by the adversary, so
their conditional losses can be averaged independently. The random
comparator is evaluated separately at each terminal branch. Shared and fresh
draws induce different loss-history laws. Reusing shared-history frequencies
for fresh draws, or replacing the random comparator by a fixed one, would
be incorrect. Averaging using the fresh process's own history probabilities
is valid here. More generally, independent current draws permit the usual
conditional-expectation argument; conditioning on the entire final loss
list need not preserve those marginal probabilities.

In particular, for fresh draws and nonanticipating losses the one-step
potential proof of (1) applies to conditional expected losses given the past.
The difference between actual and conditional cumulative loss has mean zero;
the terminal comparator is retained on each path. This gives the usual
adaptive fresh-noise extension of (1). The current Lean model formalizes
fixed lists, not this conditional stochastic argument. Shared noise fails
because its conditional law given earlier actions is no longer `Q`.

| T | eta | probes | fixed prefix H | shared expected regret | fresh expected regret | pathwise shared lower bound |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 1/4 | 6 | 42 | 102.121 | 5.847 | 81.047 |
| 1,024 | 1/8 | 7 | 72 | 432.799 | 12.013 | 391.969 |
| 4,096 | 1/16 | 8 | 130 | 1,766.831 | 24.497 | 1,686.621 |

These are exact rational expectations, displayed rounded. The checker
visits 64/128/256 feedback histories and confirms total probability one.
Maximum executed loss numerator-plus-denominator sizes are 13/15/17 bits.
No Monte Carlo or physical random source is used.

An oblivious alternating sequence already distinguishes risk. At `T=2k`,
`d=(+1,-1,...)` and positive rate, shared regret is
`k*1_{0<Z<=eta}`. If `p=F(eta)-F(0)`, both couplings have mean `k*p`, but

\[
 \operatorname{Var}(R_T^{shared})=k^2p(1-p),\qquad
 \operatorname{Var}(R_T^{fresh})=
 k\{F(0)[1-F(0)]+F(\eta)[1-F(\eta)]\}.
\]

The saved audit checks shared moments over all atoms and fresh moments by
the four independent action pairs per cycle. For continuous logistic noise
and `eta=Theta(T^-1/2)`, shared variance is `Theta(T^1.5)`, versus `O(T)`
for fresh noise. A linear-regret shared trajectory has probability
`Theta(T^-1/2)`. This is a written asymptotic consequence, not a new
high-probability upper theorem.

## Benchmarks under the oblivious expected-regret contract

`shared_learning.py` draws and certifies one canonical quantile, prepares
integer score coefficients once, and reuses them. It has an exact bigint
fallback and counts generated backend padding. `verify_shared.py` uses a
separate header-plus-action-stream protocol, reconstructs the quantile once,
and checks every score comparison and tie. It never labels this stream as
fresh per-round sampling. The same quantile certificate can accompany a
complete action packet without being repeated `T` times.

Sixteen unchanged cycle-7 inputs/rates/seeds cover 64/256 rounds and
64/256/1,024 actions. Fresh eager, fresh lazy and shared modes all use MPFR
with the same canonical marginal law. There are 48 traces, 5,376 checked
decisions, three rotated warm runs, three rotated actor-plus-audit runs,
and 144 complete fresh-process jobs. The latter include input staging,
imports, decoding, trace and common policy/resource audits, serialization,
hashes and current-executable native RSS. Source bytes/hashes are retained.

Ratios below are baseline time divided by shared time, summarized across
the sixteen case medians:

| baseline | actor median ratio (range) | verified pipeline median ratio (range) | complete cold median ratio (range) |
| --- | ---: | ---: | ---: |
| fresh eager | 18.07 (3.17–32.95) | 21.37 (12.36–39.97) | 1.285 (0.947–1.756) |
| fresh lazy | 55.57 (3.47–233.63) | 8.46 (2.70–46.46) | 1.075 (0.946–1.276) |

Shared is faster in all sixteen warm actor/verified comparisons, fourteen
eager cold comparisons and thirteen lazy cold comparisons. Margins near one
are observational, not statistically established speedups. A 256-round,
64-action quadratic still spends about 5.1 seconds in the complete job,
dominated by the common expectation/geometry audit. The virtualized host was
not CPU-isolated; the final run has no concurrent local builds or audits.
The completed verifier's input validation is included. No confidence interval
or hardware/general-system performance claim is made.

Shared requests 24 ideal bits and generates one 64-bit PRNG word, with 40
unused bits. Fresh eager requests 1,536–6,144 bits; fresh lazy requests
98–1,636 on these executed seeds. Thus requested-bit savings against eager
are 98.44–99.61%, while generated-word counts remain separately visible.
The action packet is identical in size, not necessarily in content.
Complete canonical JSON proofs shrink by a median factor 2.48 versus eager
and 3.10 versus lazy. Shared process `VmHWM` is 26.82–30.34 MiB, overlapping
the baselines; no consistent memory or energy improvement is established.

Two action seeds are not an accuracy distribution estimate. Shared realized
regret is worse on several inputs even though the full marginal expected
interval is unchanged. The all-atom risk and adaptive tests explain why the
expected-regret contract must remain explicit. This baseline supersedes a
fresh-only performance recommendation on oblivious inputs, not the earlier
measurements under their stated fresh-draw contract.

## Remaining work

Primary Kalai–Vempala/Hutter–Poland PDFs were requested but denied by the
network proxy. Located bibliographic metadata is not a primary proof audit.
Random-walk perturbations and limited-randomness online learning remain
comparison targets. The next question is how much randomness refresh is
needed for a specified confidence/adversary contract, including restart or
block-coupling baselines. This checkpoint does not advance shtuka existence,
general tensor reductions, industrial optimization or measured energy.
