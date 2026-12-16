# How often must a scalar perturbation change?

16 December 2026, cycles 9–10. These are **locally derived candidate results**
with complete written proofs and exact continuous-noise examples. External
priority relative to adaptive FPL and randomness-reuse literature is open.
The actual finite-law two-round lemma and its sharp witness are now Lean
theorems. The arbitrary-law, conditional-history and full-horizon
composition remain paper proofs. Entropy, majority prediction and potential
smoothness are established ingredients.

## Model and refresh lower bound

There are two actions, with signed cumulative loss difference `s`. Scalar
FPL chooses left precisely when `Z<=eta*s`, including ties, with fixed
`eta>0`. An announced partition has nonempty block lengths `L_1,...,L_m`
summing to `T`. The scalar stays unchanged inside each block. Block scalars
can have arbitrary laws and arbitrary dependence; finite support, bounded
support, a density and independent refreshes are unnecessary. Only the
current scalar and the cumulative losses enter this score comparison.
The private scalars' joint sampling law is fixed before play. The adversary
observes actions, not the current draw.

The adversary chooses a binary endpoint loss vector before the current
action; the learner receives the loss afterward. The adversary observes the
action and may compute conditional action probabilities from the public
policy and past observations. This is an
information-theoretic adversary; its probability computations are not free
operations in a computationally restricted adversary model.

For the uniform law used below, its conditional probability is computed
from one posterior interval in a constant number of rational operations.
Endpoints come from the input bounds and integer-state thresholds, so
their bit sizes are bounded by the input bit sizes plus `O(log T)`.

**Candidate theorem.** A nonanticipating adversary forces

\[
 \mathbb E R_T\ \ge\ {1\over4}\sum_{j=1}^m\lfloor L_j/2\rfloor
 \ \ge\ {T-m\over8}.                                      \tag{1}
\]

Consequently, a uniform adaptive average-regret guarantee `epsilon` within
this reuse architecture requires `m>=T*(1-8*epsilon)`. Vanishing average
regret requires refreshes on all but `o(T)` rounds. This is a restriction on
holding the same scalar in the score, not a lower bound on all optimization
methods or every possible implementation of a fresh marginal policy.

### Two-round proof

Condition on any positive-probability history before a pair of rounds inside
one block. Write `theta=eta*s` and let `F` be the conditional CDF of the
currently held scalar, with `p=F(theta)`. Charge loss one to the conditionally
more likely action, and zero to the other. On the second round use the same
majority rule after observing the first action.

If `p>=1/2`, first charge the left action. The next threshold is
`theta-eta`, regardless of the actual first action. Put `c=F(theta-eta)<=p`.
On the first-left branch, the unconditional masses of the second left/right
actions are `c` and `p-c`; the majority choice costs `max(c,p-c)`. On the
first-right branch the second action is certainly right, costing `1-p`.
Including first-round cost `p`, the expected pair cost is

\[
 1+\max(c,p-c)\ \ge\ 1+p/2\ \ge\ 5/4.
\]

If `p<1/2`, charge right first. The next threshold is `theta+eta`. For
`q=F(theta+eta)>=p`, the first-left branch is certainly left on round two;
the first-right branch has unconditional second-action masses `q-p` and
`1-q`. Expected pair cost is

\[
 1+\max(q-p,1-q)\ \ge\ 1+(1-p)/2\ \ge\ 5/4.
\]

These are unconditional branch masses given the initial history; no division
by a possibly zero branch probability occurs. CDF monotonicity and the tie
convention handle atoms. The `5/4` learner-loss constant is attained by
`p=1/2,c=1/4` (for example a suitable uniform law and threshold step).

This local bound is also an exact two-round performance-estimation LP.
In the left-majority branch, minimize `1+u` subject to
`u-c>=0`, `u-p+c>=0`, `p-1/2>=0` and the CDF feasibility constraints.
Half the sum of those first three inequalities is `u-1/4>=0`.
Thus `(1/2,1/2,1/2)` is a rational dual certificate, and
`p=1/2,c=1/4,u=1/4` is a realizable matching witness. The conditional
branch masses encode a two-round interaction which a marginal-only
description omits. This proves sharpness of the local learner-loss constant,
not sharpness of the global regret constants in (1).

### Exact local value and the finite-support refinement

The four threshold bands are
(-infinity,theta-eta], (theta-eta,theta], (theta,theta+eta],
and (theta+eta,infinity). Write their conditional probabilities as
a,b,c,d, summing to one. The four useful causal endpoint-loss strategies
have expected losses 1+a, 1+b, 1+c and 1+d. In the other four strategies,
the second loss charges an action that is impossible on one first-action
branch, instead of the certain action; switching that loss increases the
payoff. Consequently the exact maximum over all eight causal strategies is

\[
                  1+\max\{a,b,c,d\}.                         \tag{5}
\]

This gives a finite-state two-round PEP with no relaxation gap: any band
probability vector is realizable by four sites when eta>0. If the
conditional scalar law has support at most M, at most min(M,4) bands
are nonempty. Hence the sharp universal pair learner-loss value against
these eight endpoint-loss strategies, allowing the scalar law and positive
rate to vary within this support class, is

\[
                    1+{1\over\min(M,4)},\quad M\ge1.          \tag{6}
\]

For M=1,2,3,4, equal masses on the first M sites of
[-1/2,0,1/2,1], at state zero and rate 1/2, attain respectively
2, 3/2, 4/3 and 5/4. For M>=4 use the four-site law, since the
class allows support *at most* M. This sharpness concerns one local
learner-loss game, not full-horizon expected regret.

The support refinement also follows directly by choosing a band containing
a heaviest atom: its mass is at least 1/M. For announced reuse blocks
whose conditional scalar support is at most M, pairing and the same
single global comparator therefore give the stronger paper bound

\[
 \mathbb E R_T\ge {1\over\min(M,4)}
                    \sum_j\lfloor L_j/2\rfloor.              \tag{7}
\]

The new adversary may choose its first loss from all four band masses;
it need not be the first-round majority rule used to prove (1).
Thus (7) is not attributed to an unchanged majority adversary. Its
arbitrary-law conditional composition and priority remain to be audited.

The band constraint contains more information than a bare source-entropy
cap. For example, support three gives pair learner-loss excess above one
of 1/3, whereas the classical entropy/majority argument using only
H<=log2(3) gives 1-log2(3)/2. With four sites that entropy-only bound is
zero and the structural excess remains 1/4. These constants concern this
score architecture and endpoint-loss game; they are not stronger bounds
for unrestricted randomized online learners.

Cycle 10 formalizes the actual weighted causal pair loss in
Dynamics/OnlineLearning/ScalarFeedback.lean. The second loss is a function
only of the first observed action. The LowerBound/OnlineLearning/
PerturbationReuse.lean theorem constructs the adversary for every finite
weighted law, every starting state and every nonnegative fixed rate.
The cardinality theorem strengthens this to 1+1/M for M labels, by reusing
the existing atom/CDF-increment theorem and choosing a heaviest atom.
Together with the 5/4 theorem, this gives the lower side of (6); a separate
Lean witness proves the matching upper side for M=1,2,3.
The four-site sharpness theorem uses weights 1/4 at [-1/2,0,1/2,1], rate 1/2 and
state zero: one strategy attains 5/4 and all eight causal endpoint-loss
strategies cost at most 5/4. Atoms on all three thresholds also exercise
the tie convention. This is learner-loss sharpness, not a global regret
minimax certificate. Arbitrary conditional laws and block aggregation are
not smuggled into this finite statement as assumptions.

Pair disjoint successive rounds inside each block. Each pair has expected
learner loss at least `5/4`; any unpaired round has loss at least `1/2`.
Thus total expected learner loss is at least
`T/2 + sum(floor(L_j/2))/4`. Each loss vector's two coordinates sum to one,
so the **global** better fixed action loses at most `T/2` on every path.
Subtracting this single comparator proves (1). This does not add lower
bounds against different block comparators.

### A different PEP for actual external regret

The local learner-loss optimum does **not** minimize actual external regret.
This distinction has an exact two-round counterexample, not just a missing
global proof. Start at state zero with positive rate and the same four band
masses a,b,c,d. Subtract the better fixed action on **each realized loss
branch**, rather than replacing that comparator by its upper bound one.
The exact maximum expected external regret over the eight strategies is

\[
                  \max\{2a+b,\ c+2d\}.
\]

To see this, first charge left. On the first-left branch, charging left
again gives regret mass 2a+b, while charging right gives b. On the
first-right branch both second losses have zero regret. Thus the maximum
for this first choice is 2a+b. First charging right gives c+2d, by the
symmetric calculation; the first-left branch now contributes zero.
This includes all eight strategies and the branchwise comparator.

Since (2a+b)+(c+2d)=1+a+d>=1, the minimum possible worst-case regret is
1/2. It is attained at a=d=0,b=c=1/2 by two atoms at +/-eta/2.
For one atom the minimum is one, attained in either middle band.
These small-horizon regret constants are consistent with established
binary prediction bounds; no new unrestricted minimax rate is claimed.

By contrast, minimizing the learner-loss value in (5) forces all four
masses to 1/4 and gives worst-case regret 3/4. At rate 1/2, the Lean
learner-loss witness [-1/2,0,1/2,1] therefore has regret value 3/4,
while [-1/4,1/4] with equal weights has value 1/2. The former's
learner-loss value is 5/4, the latter's is 3/2. Sharpness of the
learner-loss certificate does not select a regret-optimal perturbation.
The symmetric four-midpoint law [-3/4,-1/4,1/4,3/4] has the same four
band masses and values, so this separation also holds for zero-mean,
bounded laws.
These exact regret calculations are independently enumerated in the Python
tests; this adaptive-regret PEP is a paper result, not a Lean theorem.

For longer endpoint-loss games, all possible scalar comparisons lie on
at most 2L threshold cells. A finite-history PEP can use their masses,
posterior intervals and signed states, with the **actual comparator**
in its terminal objective. A proposed LP/dynamic-program formulation
must prove cell realizability and a valid adversarial separation oracle
before its optima become theorem claims. This is a next investigation,
not an implemented multi-round solver.

## Comparison capacity for long reuse blocks

The same majority adversary also satisfies

\[
 \mathbb E R_T\ge {1\over2}\left[
 T-\sum_j\min\{L_j,\log_2(2L_j)\}\right].                  \tag{2}
\]

This supplements (1), giving a stronger bound on long blocks. Condition on
the history at a block start. Its initial signed state `s_0` is known.
Since all selected losses have signed difference `+1` or `-1`, every queried
threshold belongs to
`{eta*(s_0+k): -(L-1)<=k<=L-1}`. At most `2L-1` points partition the real
line into at most `2L` half-open cells, with endpoints assigned according to
the left tie convention. Two scalars in one cell induce identical block
actions and losses, by induction: their comparisons agree at every possible
threshold and the adversary sees the same preceding actions.

The block action word therefore has conditional Shannon entropy at most
`min(L,log2(2L))`, even for continuous perturbations. Apply the entropy chain
rule over blocks and the majority-prediction argument from
[the shared-randomness note](shared_randomness.md), which gives
`E R_T >= (T-H(actions))/2`. This proves (2). It bounds entropy of a finite
comparison pattern; differential entropy of the real scalar is not used.

For `m` equal blocks, (2) reads
`E R_T >= (T-m*min(T/m,log2(2T/m)))/2`. The fresh case has length one and
zero lower bound. Near length two, (1) is stronger. Both bounds concern the
same adversary, so their maximum is valid.

## Achievability and resource interpretation

Refreshing every round permits the classical fresh-FPL guarantee. For
Uniform[-R,R] noise, the potential
`P(t)=E max(0,t+Z)` equals zero for `t<=-R`, `(t+R)^2/(4R)` in the middle,
and `t` for `t>=R`. It has `P(0)=R/4`, derivative Lipschitz constant
`1/(2R)`, and `P(t)>=max(0,t)`. The usual conditional potential argument gives

\[
 \mathbb E R_T\le {R\over4\eta}+{\eta\over4R}\sum_t d_t^2.
\]

For unit-bounded differences, `eta=R/sqrt(T)` gives `sqrt(T)/2`, including
nonanticipating adaptive losses with independent current draws. This is a
classical smooth-potential specialization, not a new minimax upper rate.
Together with (1), it matches the first-order refresh fraction needed for
vanishing regret in the announced scalar-reuse model.

### A matching three-parameter regret frontier

Restrict to a common finite marginal law on at most `M` sites and a joint
sampling law fixed before play, with a fixed positive rate and the announced
partition. Adaptive loss histories can depend on previous actions; their
realizations need not be statistically independent of the perturbations. Let
`r=T-m`. For horizons divisible by four, the minimax worst-case expected
regret within this class satisfies

\[
 \inf_{\text{rate, law, coupling}}\ \sup_{\text{causal losses}}
 \mathbb E R_T
   =\Theta\bigl(\sqrt T+T/M+r\bigr).                        \tag{3}
\]

This candidate composition has three lower ingredients. Equation (1) gives
`r/8`. The existing universal finite-law theorem gives `T/(4*(M+2))` on
some oblivious input: at every fixed round the marginal law is unchanged by
an announced coupling. The classical `Omega(sqrt(T))` binary prediction
bound also applies. For completeness, independent oblivious Rademacher loss
differences give expected regret `E abs(S_T)/2`; their second and fourth
moments are `T` and `3T^2-2T`. Hölder interpolation gives
`E abs(S_T)>=sqrt(T/3)`: indeed,
`E S_T^2 <= (E abs(S_T))^(2/3) * (E S_T^4)^(1/3)`. Averaging then fixes
a deterministic hard input.
Taking the maximum of these three lower bounds gives their sum up to a
constant. For `M>=1`, a common lower constant `1/36` suffices.

For the upper construction, use independent uniform midpoint values on
`M` sites in `[-1,1]`. Their CDF differs from the continuous uniform CDF
by at most `1/(2M)`. At each block's first round, independence from the
past allows the conditional discrepancy/potential argument. On each reused
round, actual expected loss differs from that ideal potential probability
by at most one, since both losses lie in `[0,1]`. The discrepancy is
charged only on the `m` fresh rounds, so the `T/(2M)` term below can also
be replaced by `m/(2M)`. Telescoping the same
potential along the actual adaptive loss path therefore gives

\[
 \mathbb E R_T\le {1\over4\eta}+{\eta T\over4}
                         +{T\over2M}+r.                  \tag{4}
\]

Choose a dyadic `eta` between `1/(2*sqrt(T))` and `1/sqrt(T)` to obtain
`3*sqrt(T)/4+T/(2M)+r`, using `O(log T)` rate bits. For `M=2^b`, each
midpoint is an exact dyadic coordinate with `b` fractional bits. The law
is represented implicitly without an `M`-entry table; no
transcendental quantile evaluation is required. This defines a separate
uniform-noise optimization policy. Cycle 10 implements and compares it
with the ATG logistic policy under separate exact expected-accuracy
contracts; see [uniform arithmetic and proofs](uniform_sampling.md).

Equations (3)–(4) are paper results, not full-program, Lean, unrestricted
oracle or energy claims. The upper construction uses classical uniform
smoothing; the candidate contribution is the matching resource dependence
combined with the actual reuse obstruction. Primary adaptive-FPL,
limited-randomness and low-switching literature must be audited before a
priority claim. Arbitrary secret/adaptive refresh timing is outside (3).

For a fixed finite marginal law, the oblivious finite-support lower bound
still applies to any announced coupling, by equality of per-round marginals.
An eager implementation drawing a complete `b`-bit quantile word per block
therefore needs `b=Omega(log(1/epsilon))` and `m=T-o(T)` for vanishing adaptive
error. Its prescribed complete-word cost is `Omega(T log(1/epsilon))`.
Classical direct binary interval sampling can instead realize these fresh
dyadic finite-law probabilities with fewer than `2T` expected ideal bits, while
computing exact CDF counts is a separate resource. This is an implementation-
class separation, not an unrestricted expected-randomness lower bound.

Secret/adaptive refresh timing, changing rates inside a block, conditional
rescaling of a retained random source, and deterministic convex-mixture
actions require separate analysis. The theorem does not rule them out.

## Exact continuous-noise validation

`reuse_attack.py` integrates independent continuous Uniform[-1,1] perturbations
on announced blocks at fixed rate `1/8` and horizon 64. It splits posterior
intervals at exact rational score thresholds and records every positive-mass
action word. A state-probability recursion accumulates actual learner loss.
The global comparator is `(T-abs(final_signed_state))/2` on each path.

The independent standard-library verifier uses a different construction:
partition the entire noise interval at **all possible** integer-state
thresholds, simulate one representative of every cell, and aggregate words.
Every point in a cell has the same behavior; this is exact integration, not
Monte Carlo. A separate joint distribution of state and learner loss checks
the producer's weighted-cost recursion and random global comparator.

| block length | refreshes | expected regret | pair lower bound | capacity lower bound |
| ---: | ---: | ---: | ---: | ---: |
| 64 | 1 | 32.625 | 8 | 28.5 |
| 16 | 4 | 29.226 | 8 | 22 |
| 4 | 16 | 23.551 | 8 | 8 |
| 2 | 32 | 16.173 | 8 | 0 |
| 1 | 64 | 2 | 0 | 0 |

Rounded display values accompany exact saved fractions. Five cases check
1,445 reachable conditional block paths and normalized joint probability.
No observed speed, energy or industrial improvement follows from this
theoretical draw-count experiment. The actual finite two-round causal
loss lemma is now Lean checked. Composing it with the existing finite-history
APIs for the full refresh theorem remains a priority. No duplicate
product-law machinery is introduced here.
