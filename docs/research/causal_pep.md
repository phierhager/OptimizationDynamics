# Scalar reuse: a constant-gap limit and a finite-horizon PEP

16 December 2026, cycle 11. The specialized tracking bound, game reduction
and resource composition are **locally derived candidate results** with
priority unresolved. Bellman induction, sequence-form LPs, dual flow,
rational certification and prediction from past observations are established
tools. The new scalar tracking guarantees are Lean checked; the complete
LP reduction and matrix-size argument have written proofs and exact
independent certificate checks.

## Model

There are two actions. A private scalar Z is held fixed, the rate eta is
constant and positive, and the learner chooses left exactly when
Z <= eta*s, where s is the cumulative right loss minus left loss.
The adversary chooses d in {-1,+1} before seeing the current action:
d=-1 charges left and d=+1 charges right. It observes the action afterward.
The horizon and past losses/actions are public. The initial state is zero.
The external comparator is the better **single fixed action on the actual
realized loss path**.

No density, bounded support, finite support, finite source entropy or
computable CDF is assumed for Z. The statements concern this scalar-score
architecture. Time-varying rates, hidden refreshes and deterministic
convex-mixture actions are different models.

## A law-independent attack with constant mistakes

Normalize the private scalar to x=Z/eta. Every queried threshold s is an
integer, moving by one at every round. A first change between two consecutive
observed actions puts x in (k-1,k] for a known integer k. For every subsequent
integer threshold s,

\[
                         x\le s\quad\Longleftrightarrow\quad k\le s.
\]

**Proof.** The two consecutive thresholds differ by one. Opposite comparisons
therefore bracket x between them, with equality assigned to the left action.
If s<k, integrality gives s<=k-1<x; if s>=k, then x<=k<=s.
This is the lattice constraint that fails for changing rates.

Use the following causal predictor/adversary.

1. Choose an initial predicted action and charge it.
2. Until the first observed action change, predict the preceding action
   and charge that prediction.
3. On the first change, record k. Thereafter predict using k<=s and charge
   that predicted action. Its state update then ignores further observations.

The prediction is fixed before the current action. The first prediction
can be wrong once. Before the first change the preceding-action predictor
is correct; the first change can cause one further mistake and identifies
the cell. Every later prediction is correct. If no change occurs, only
the initial error is possible.

Consequently, for **every real draw** the actual learner loss is at least
T-2. Since the two loss coordinates sum to one each round, the actual
comparator is at most T/2. Thus the deterministic attack gives

\[
                            R_T\ge T/2-2.                       \tag{1}
\]

If the initial prediction is one fair bit independent of the private
scalar, its expected initial error is 1/2. At most one further error is
possible, so pointwise in Z, averaging only that adversary bit gives

\[
       \mathbb E_{\rm first\ bit} L_T\ge T-3/2,\qquad
       \mathbb E_{\rm first\ bit} R_T\ge T/2-3/2.                \tag{2}
\]

Each of the two executions subtracts its **own** comparator. It is not
valid to transfer a shared loss history or comparator between them.
At T=6,Z=0,eta=1, initial-right tracking has regret one and the fair
average has regret 3/2. These attain (1) and (2) for this controller.
They do not prove that the controller is minimax optimal.

The controller uses O(T) integer updates/comparisons on O(log T)-bit
integers, hence O(T log T) elementary bit work and O(log T) bits of
mutable mathematical state. It uses no CDF query or real arithmetic.
Losses need constant precision; the randomized version uses one adversary
bit. These are abstract resource bounds, not Python object sizes or energy
measurements.

### Formal scope

LowerBound/OnlineLearning/ScalarTracking.lean defines predict and update
on public state and a supplied binary observation. Its execution evaluator
obtains that observation from the original scalar comparison, then constructs
the actual signed loss list. The invariant records either a past truthful
observation or the identified lattice cell. A decreasing mistake allowance
proves the full pathwise learner-loss bound by induction.

The public regret_lower_bound and paired_regret_lower_bound use the
existing pathLossFrom/pathRegret model and actual comparator totals.
They have no assumed regret premise and no finite-noise law parameter.
The paired theorem averages two distinct causal executions, not a random
loss list inside a fixed-list expectation theorem. The regression module
kernel-checks the T=6 equality witnesses and ties.

## Matching leading coefficient and refresh consequences

Let V_T be the minimax expected external regret over scalar laws and
positive constant rates, against causal endpoint losses. The rate can be
absorbed into the scalar law. Equation (2) supplies a universal lower bound.

For an upper bound, zero noise is ordinary FTL with a fixed left tie
preference. Its regret increases by one exactly when the cumulative expert
losses are tied and the adversary charges the preferred action. On other
rounds, learner loss and the minimum expert loss increase equally. Such
regret-increasing tie events must be separated by at least two rounds.
Hence every loss path has regret at most ceil(T/2).

A stronger classical tie-randomization specialization uses equal atoms
at +/-eta/2. Outside ties this is FTL; at every tie it uses the same private
initial preference. Its regret is the number of charged-preference tie
events. The first event has expected cost 1/2, by nonanticipation; at most
floor((T-1)/2) later events are possible. Charging the revealed preferred
action on every later tie attains this bound. This gives

\[
 T/2-3/2\ \le V_T\ \le
 \begin{cases}(T-1)/2,&T\ {\rm even},\\ T/2,&T\ {\rm odd}.\end{cases}       \tag{3}
\]

In particular V_T=T/2+O(1). The upper counting argument is a written
classical FTL specialization, not a new Lean theorem or a new unrestricted
prediction lower bound.

On announced nonempty reuse blocks of lengths L_j, reset the tracker
at each boundary. Its single-block learner-loss estimate holds from every
public integer state and for every held scalar. With independent fair
adversary bits at block starts, conditional averaging gives

\[
             \mathbb E R_T\ge T/2-3m/2,                       \tag{4}
\]

even with arbitrary dependence among the m private scalar draws fixed
before play. The deterministic version gives R_T>=T/2-2m pathwise.
Subtract one global comparator bounded by T/2; do not sum block regrets.
The conditional block composition is a paper corollary, not a new
product-law formalization.

For m=o(T), (4) and the FTL upper bound give leading minimax coefficient
1/2. The earlier entropy-capacity bound already implies that coefficient;
the new content is the constant/O(m) remainder and a law-blind efficient
attacker. The remainder improves the earlier
comparison-capacity lower bound's O(sum log L_j) to O(m), with an explicit
computationally efficient adversary. Near fresh sampling, the earlier
pair bound sum floor(L_j/2)/4 remains stronger. The maximum of these
lower bounds is valid; they cannot simply be added.

### Law-blind pair mixing and uneven block lengths

The four causal strategies used in the two-round proof have learner losses
1+a,1+b,1+c,1+d, where a,b,c,d are the four threshold-band masses.
A uniform mixture therefore has cost exactly 5/4 **pointwise in the private
scalar**, since the four one-point band indicators sum to one. No CDF
computation or knowledge of the law is needed. The mixture uses two fair
adversary bits per pair. Its second bit is unnecessary on the first-round
uncharged branch, giving 3/2 expected bits per pair if bits are read lazily.
This is classical minimax mixing applied to the specific scalar game.

The new uniform_pair_loss Lean theorem proves this equality using the
existing actual causal pair evaluator. A fresh uniform mixture per pair
and one fair prediction on an unpaired round achieve learner loss at least
L/2+floor(L/2)/4 on a block of length L, for any conditional scalar law.
Both this pairing controller and the tracker are law blind and use constant
loss precision.

Choose the controller by the announced block length. Subtracting one
**global** comparator gives the stronger profile bound

\[
 \mathbb E R_T\ge\sum_j b(L_j),\qquad
 b(L)=\max\{\lfloor L/2\rfloor/4,\ L/2-3/2\}.             \tag{5}
\]

The four small values are b(1)=0,b(2)=1/4,b(3)=1/4,b(4)=1/2;
for L>=4 the second expression dominates. For every integer L>=1,
b(L) is at least each of (L-1)/8, (L-2)/4 and (L-3)/2. Check L=1,2,3
directly; for L>=4 use b(L)=(L-3)/2. Summing yields

\[
 \mathbb E R_T\ge\max\left\{
 {T-m\over8},\ {T-2m\over4},\ {T-3m\over2}\right\}.       \tag{6}
\]

This is the convex lower envelope of the controller profile, not a sharp
full minimax formula. The middle facet strengthens the previous maximum
of the coarse pair and tracking bounds when T/m is between three and four.
The profile bound can be stronger on heterogeneous blocks. Its conditional
composition and facet derivation are paper proofs. The single-pair equality
and single-block tracking paths are Lean checked. No separate block
comparators are introduced.

## Exact finite-horizon game

Every possible threshold in T rounds belongs to
{1-T,...,T-1}. These split the real line into 2T half-open comparison
cells. Every real scalar law induces a probability vector w on those
cells; conversely, any such vector is realized by one atom per cell.
Moving an atom inside its cell, including to the permitted endpoint,
preserves every action against every causal endpoint adversary.

A public information state is (t,s,I), where I is the interval of cells
consistent with previous observed comparisons. At that state, choose
d before splitting I into the current left/right observation subsets.
The next state is (t+1,s+d,I_left) or (t+1,s+d,I_right).
The conditional distribution of the scalar is the original law restricted
to I: the adversary's own history probabilities are constant across scalars
consistent with that public history. Time, signed state and I therefore
suffice for the continuation problem, even for an adversary with full recall.

Use unnormalized continuation values, so impossible probability-zero
branches require no division. At a terminal state the value is

\[
             -{T-|s|\over2}\,w(I).
\]

At earlier states the Bellman value is the maximum over the two losses
of current charged mass plus the two continuation values. This retains
the branchwise comparator exactly. Minimizing the root value over w is
an LP: each Bellman alternative is one linear inequality. For fixed w,
backward induction gives both its value and an attaining causal response;
the LP therefore has no relaxation gap.

The first action change identifies a single cell, by the lattice lemma.
Before that, the posterior is a left or right tail. Among B=2T cells,
there are only 3B-3 possible nonempty tail/singleton intervals. At depth t
there are t+1 signed states. Thus the number of nonterminal public states
is at most (6T-3)T(T+1)/2=O(T^3), rather than a full adversary tree.

### Cumulative coordinates and dual certificates

In direct cell weights, a known-action tail can charge a sum over
Theta(T) weights. Such states give Theta(T^4) stored inequality
coefficients in the explicit weight formulation. For a lower-bound
family, take times proportional to T, a visited minimum threshold
negative proportional to T, and a nonnegative current threshold reachable
after that minimum. There are Theta(T^2) such all-left states at each
of Theta(T) depths; their posterior tails contain Theta(T) cells.
Their left-charge Bellman rows contain all these weight coefficients.

In cumulative coordinates P_k=sum_(i<k) w_i, every interval mass is
P_b-P_a. Each Bellman row has O(1) coefficients, and monotonicity of P,
with P_0=0,P_B=1, exactly enforces a probability law. This gives
O(T^3) nonzero inequality coefficients, with O(log T)-bit integer
coefficients/indices. This is a change of basis in an established LP,
not a new general sequence-form or Bellman method.

Nonnegative dual flows split each decision state's incoming reach between
the two available losses; both possible action observations receive
the corresponding reach. Exact conservation at every public state and
a uniform lower payoff for every pure noise cell give a lower certificate
for every scalar law. A primal finite law and exact Bellman induction
give the upper certificate. Equality certifies minimax optimality.
The independent standard-library checker uses bit masks for posteriors
and separately scores all pure private cells. No solver status, tolerance,
float objective or assumed regret bound is trusted.

## Evidence and limits

Small tests enumerate all eight two-round and all 128 three-round causal
adversaries. With the two-middle-cell law at horizon three, the oblivious
maximum is one while the adaptive maximum is 3/2. This checks that the
history interactions are material.

Exact certificate examples include V_3=5/4, V_8=13/4,
V_16=115/16, V_24=54371/4868 and V_32=15531/1024.
The synthesized optimal laws can differ from the laws minimizing local
learner loss. Discovery and certificate costs are additional resources;
there is no claim of a faster online optimization implementation.

Floating reconstruction is deliberately fallible. At horizon 32, the
default-tolerance weight LP failed exact flow reconstruction while cumulative
coordinates passed. Tightening both solver feasibility tolerances to 1e-9
reversed that outcome: weights passed and cumulative coordinates failed.
The two accepted certificates give the same exact value. Therefore neither
smaller tolerance nor a sparse basis guarantees easier rational certification.
The stronger baseline is retained in the complete-job comparison.

### Complete-job computation and memory

The saved comparison contains 48 fresh-process jobs: four horizons, two
coordinate systems, two explicitly requested feasibility tolerances and
three rotated repetitions. Every successful job includes interpreter and
imports, input staging, matrix assembly, numerical solve, exact rational
reconstruction, independent audit, serialization and parent capture.
Current-executable VmHWM includes native solver/library allocations.
It is sampled after proof serialization, or at rejection for failed jobs;
the later worker output and parent capture are included in wall time.
The measured implementations' hashes are stored and match the source files.

| T | weights, 1e-7 | cumulative, 1e-7 | weights, 1e-9 | cumulative, 1e-9 |
| --- | ---: | ---: | ---: | ---: |
| 8 | 0.819 s | 0.831 s | 0.850 s | 0.810 s |
| 16 | 1.094 s | 1.209 s | 1.095 s | 1.117 s |
| 24 | 4.017 s | 3.282 s | 2.458 s | 3.421 s |
| 32 | rejected, 18.321 s | 15.403 s | 9.609 s | rejected, 19.116 s |

These are complete-job medians of three, with all raw repetitions saved.
Forty-two jobs certify and six reject. Rejection timings measure attempts
ending at rejection, not valid optimization results. At horizon 24 the
cumulative/default form beats the direct/default form, but tightening the
direct baseline reverses that comparison. At horizon 32 the two successful
forms both certify 15531/1024; cumulative/default uses 132,612,096 median
peak RSS bytes versus 165,748,736 for direct/tight. This is approximately
20.0% less native peak memory and 60.3% more time.

The cumulative inequality matrix has 107,180 entries versus 253,014,
2.36 times fewer at that horizon. It is not uniformly faster. The largest
rational denominator sizes in those two certificates are 22 and 21 bits,
respectively, distinct from float64 discovery arithmetic and any learner
quantile budget. Source bounds/equalities and certificate JSON size are
separately counted. These shared-host observations have no CPU isolation
or confidence intervals; no local proof builds or audits ran concurrently
with the final timing jobs. They establish a local memory/time tradeoff,
not SOTA, energy or industrial performance.

Classical sequence-form implementations already exist, including the pinned
OpenSpiel source cited in the bibliography. The Hutter–Poland HTML lead is a
generated sentence summary, not a full primary-paper edition; it does not
resolve priority. Original adaptive-FPL and limited-randomness primary
texts still need audit. No arithmetic-tensor or absolute-shtuka lower bound
has been imported into this game without a reduction.

Cycle 11 conjectured even/odd asymptotic gaps of 5/6 and 2/3. They are
proved in the cycle 12 [periodic-probing note](periodic_pep.md) by an
all-horizon analytic sandwich, not by the finite certificates. The full
parity proof is not Lean formalized. For example, the simple
formula V_(6k)=3k-5/6+2/[3(4^k-2)] fits k=2,3 but predicts 2837/254 at
horizon 24, strictly larger than the certified 54371/4868. That exact
closed-form extrapolation is rejected.

The fixed bilateral-geometric cell law w(-r)=w(1+r)=2^(-r-2), r>=0,
now supplies the analytic upper construction. A conditional mistake
potential and a geometric tail estimate prove its uniform-horizon bound.
It is not identified with the horizon-specific exact minimax laws.
