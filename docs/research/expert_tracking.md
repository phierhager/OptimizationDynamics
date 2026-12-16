# Learning fixed private expert comparisons

16 December 2026, cycle 11. This is a **locally derived candidate theorem
with a complete written proof and independent exact execution checks**.
External priority remains open. The general finite-expert controller is
not fully Lean formalized; its two-action tracking core and local pair-cut
step are. Standard finite-order
descent, adjacent-threshold inference and FTL counting are established
ingredients, not newly invented tools.

## Model and controller

There are n>=2 explicitly indexed experts. Their public cumulative losses
C_i are nonnegative integers, initially zero. The learner chooses the
lexicographically least pair

\[
                         (C_i-\theta_i,\ i),
\]

where the private real vector theta stays fixed. This is ordinary
fixed-rate FPL after dividing its static perturbations by a positive rate.
The vector can have any joint law, dependencies, support or entropy.
An adversary chooses a one-hot loss e_j before seeing the current action,
then observes the winning expert index. Its own random bits are independent
of the private vector.

For a learned unordered pair, store an oriented record (a,b,d), meaning
that expert a wins this pair exactly when C_a-C_b<d, and b wins otherwise.
The record contains only expert indices and a public integer threshold.

At the first round, choose any public prediction. On later rounds start
from the preceding observed winner. Repeatedly move to an expert that
beats the current candidate according to a learned comparison, until no
such expert exists. Charge that candidate. After observing the actual
winner, every mistake after the first round reveals a previously unknown
pair and its permanent integer cut.

The public prediction function receives only C, the learned cuts, the
previous observed winner and an initial prediction. It never receives theta.
The execution simulator supplies theta only to the environment's argmin.

## Why one mistake identifies a new pair

Inductively assume every stored comparison is correct for **all** integer
cost vectors. A descent follows the true strict lexicographic score order,
so it cannot cycle and takes at most n-1 steps. Its terminal candidate j
has no known better competitor.

Let a be the preceding observed winner. If the preceding prediction was
wrong, the one coordinate increased was not a. Hence a remains the winner;
the descent from a is already correct. A new mistake can therefore occur
only after a was charged. Let v be a's score before that increment. Every
current expert has lexicographic score at least (v,a), and the starting
candidate a now has score (v+1,a).

The final candidate j is no worse than (v+1,a), because it was reached
by true descending comparisons. If the actual winner is k!=j, then k
beats j. This pair cannot already be learned, since j had no known better
competitor.

Now decrease j's current cost by one, counterfactually. Subtracting one
from its score preserves the lexicographic inequality, so

\[
 (C_j-\theta_j-1,j)\ \le_{\rm lex}\ (v,a)\
               \le_{\rm lex}\ (C_k-\theta_k,k).
\]

The endpoints have distinct expert indices j and k, so the resulting
comparison is strict. Thus j would win the pair after one decrement,
while k wins it at the actual current costs.

Put d=C_j-C_k. For this fixed private offset difference, the pair's
winner is monotone in the integer cost difference. It changes between
the adjacent integers d-1 and d. Therefore, for **every future integer
cost vector**, j wins exactly when C_j-C_k<d. This argument includes
private integer differences and ties: the lexicographic order decides
the endpoints. It never estimates either private offset numerically.

Store (j,k,d). The invariant is preserved and each mistake after the first
learns a new unordered pair. There are only K=binom(n,2) pairs.

## Actual regret and resources

The number of errors is at most K plus the indicator that the first
prediction was wrong. Each correctly predicted action loses one; each
mistake loses zero. The true better-fixed-expert loss is min_i C_i, at
most floor(T/n), since the one-hot losses sum to T. Hence pathwise

\[
 R_T\ge T-\lfloor T/n\rfloor-K-
                  {\bf1}\{\hbox{first prediction wrong}\}.       \tag{1}
\]

If the initial prediction is uniform over experts, its expected correctness
is 1/n pointwise in theta. Each execution has its own cost path and comparator,
so averaging (1) gives

\[
 \mathbb E R_T\ge T-\lfloor T/n\rfloor-\binom n2-1+1/n.           \tag{2}
\]

This expectation uses only the adversary's first choice. Integrating over
any private-vector law preserves it.

The descent uses at most O(n^2) integer comparisons per round by repeated
neighbor scans. Learned cuts and costs require O(n^2 log(nT)) bits of
mutable mathematical state. The total bit work is O(T n^2 log(nT)) in
the straightforward word representation. Loss coordinates need only zero
and one; the action/loss index alphabet has size n. Real arithmetic is
performed by the learner/environment, not the public predictor.

Uniform initialization uses O(log n) expected fair bits: rejection from
ceil(log2 n) bits accepts with probability greater than 1/2. There is no
further adversary randomness. This does not charge the learner's private
vector generation or real-score comparisons as free computation.

These are explicit-expert bounds. They are not polynomial-time bounds in
the feature encoding of an exponentially large combinatorial action set.

### Matching leading term

Zero private offsets are ordinary FTL. Let q be its total learner loss
and M the final minimum expert loss. At each integer minimum-loss level,
each expert can cause at most one paid FTL increment. There are at most
n such increments at each level below M and at most n-1 at the final level:
an expert remaining at loss M has never paid an increment from M.
Thus q<=nM+n-1. Since q<=T and regret is an integer,

\[
                    R_T=q-M\le T-\lfloor T/n\rfloor.
\]

Indeed, write T=nk+r with 0<=r<n. If M>=k use q<=T. Otherwise
q-M<=(n-1)M+n-1<=(n-1)k<=T-k.
Charging FTL's current winner every round attains this classical upper
bound: all T rounds are paid and the final expert counts differ by at most
one, with minimum floor(T/n).

Combining this classical upper counting argument with (2) gives the
fixed-private-vector minimax sandwich

\[
 T-\lfloor T/n\rfloor-\binom n2-1+1/n
     \ \le W_{T,n}\le T-\lfloor T/n\rfloor.                    \tag{3}
\]

For fixed n this is W_(T,n)=(1-1/n)T+O(n^2), with a law-blind polynomial
adversary and a remainder independent of T. No claim is made that the
quadratic dependence on n is optimal. The earlier finite comparison-capacity
approach already suggests the leading coefficient; the new candidate
content is the explicit finite-error controller and constant-in-T remainder.

Announced restarts of the private vector can be handled by clearing the
learned cuts at each boundary. Summing **learner losses**, then subtracting
one global comparator, gives the paper lower bound
(1-1/n)T-m*(binom(n,2)+1-1/n). Hidden restarts and changing rates do not
preserve the learned cuts and are outside this result.

## Exact validation and formal boundary

The producer saves only its chosen one-hot loss indices plus outcome
summaries. The independent standard-library verifier builds the graph of
truthful known comparisons and checks that every prediction is reachable
by a known descending path from the previous winner and has no known beater.
It does not copy the producer's greedy neighbor selection.

The checker separately verifies actual argmins, all learned pair comparisons,
the counterfactual one-decrement endpoint, unique-pair progress, mistake
counts and the realized global comparator. Ties and fractional offsets
are tested exactly with rational arithmetic. The public controller's
causality follows from its interface; these finite checks do not replace
the arbitrary-real-vector proof above.

The saved artifact contains 1,075 rational private vectors and 3,225
executions, covering 225,600 decisions. It exhausts the five-value grid
{-2,-1/3,0,1/3,2} for n=2,3,4, with all initial predictions, then checks
100 seeded vectors each at n=5,8,12. The respective maximum mistake counts
are 2,4,7,6,10,9. These are execution checks, not a hardware benchmark or
a claim that the quadratic worst-case dependence is attained in general.

The n=2 ScalarTracking module has complete Lean actual-path guarantees.
Dynamics/OnlineLearning/ExpertComparisons.lean now proves the lexicographic
unit-window implication and the permanent integer cut for all future cost
vectors. It uses Mathlib's existing product lexicographic order, including
both index tie conventions. The general graph-descent and pair-count
induction remain paper proofs; this local lemma is not the whole controller
guarantee and does not add a duplicate sampling model.

## Relation to the ordered rank-one learner

For the collinear sampled learner, scores are -eta*C_i+x_i*Z on ordered
sites in [0,1] containing both endpoints. If all adversarial losses are
the linear functions x or 1-x, cumulative losses and scores are affine
in x. Every maximizing score and the global minimizing loss occur at
endpoints; a full tie chooses the first endpoint under the usual tie rule.
These losses are unit Lipschitz.

The two-action tracking theorem therefore applies to this sampled rank-one
learner on any such finite grid, with exactly the same endpoint regret.
This is a concrete endpoint reduction, not a transfer of an arithmetic
tensor-network lower bound. Deterministic integrated-prox/convex-mixture
actions are a different policy. The arbitrary-vector one-hot theorem
above also does not automatically impose unit Lipschitz losses on a fine
ordered grid.
